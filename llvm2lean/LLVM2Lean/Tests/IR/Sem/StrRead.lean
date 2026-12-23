import LLVM2Lean.Tests.IR.Sem.Libc

/-!
# Tests of the string readers (`LLVM2Lean/IR/Sem/Libc/StrRead.lean`)

Whole programs run through the fuelled driver at the zero oracle (`Tests.IR.Sem.Libc.run`). The
guards pin the C library's readings L01-L04 (`corpus/llvm-readings`): a comparison's value is an
environment choice of the right sign (L01); `memcmp` reads both arrays whole (L02); `strncmp`,
`memchr` and `strnlen` stop at the byte that decides (L03); a string argument must be terminated
within its object (L04). Then the searches' results, the `captures` bar on the bytes a reader reads
as integers, and the attribute rows (`Fn.argEffect`). A run's `ret` prints the `i32` result
unsigned: `-1` is `4294967295`.
-/

namespace LLVM2Lean.Tests.IR.Sem.StrRead

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend LLVM2Lean.Tests.IR.Sem.Libc

/-- `main` returns the `i32` that `call` (an instruction defining `%r`) computes. -/
def intRes (globals decl call : String) : String :=
  s!"{globals}\n{decl}\ndefine i32 @main() \{\n  %r = {call}\n  ret i32 %r\n}"

/-- `main` returns the `i64` that `call` computes, truncated to `i32`. -/
def sizeRes (globals decl call : String) : String :=
  s!"{globals}\n{decl}\ndefine i32 @main() \{\n  %r = {call}\n  %t = trunc i64 %r to i32\n  \
    ret i32 %t\n}"

/-- `main` returns `1` when the pointer `call` computes is `@s + off`, or null for `none`. -/
def ptrIs (globals decl call : String) (off : Option Nat) : String :=
  let tgt := match off with
    | some k => s!"  %e = getelementptr i8, ptr @s, i64 {k}\n  %c = icmp eq ptr %r, %e"
    | none => "  %c = icmp eq ptr %r, null"
  s!"{globals}\n{decl}\ndefine i32 @main() \{\n  %r = {call}\n{tgt}\n  %z = zext i1 %c to i32\n  \
    ret i32 %z\n}"

def dCmp (f : String) : String := s!"declare i32 @{f}(ptr, ptr)"
def dCmpN (f : String) : String := s!"declare i32 @{f}(ptr, ptr, i64)"
def dChr (f : String) : String := s!"declare ptr @{f}(ptr, i32)"
def dChrN (f : String) : String := s!"declare ptr @{f}(ptr, i32, i64)"

def gAB : String := "@a = private constant [4 x i8] c\"abc\\00\"
@b = private constant [4 x i8] c\"abd\\00\""

/-! ## L01: a comparison's value is an environment choice of the right sign -/

-- At the zero oracle: -1, 0, 1.
#guard run (intRes gAB (dCmp "strcmp") "call i32 @strcmp(ptr @a, ptr @b)") == ("ret 4294967295", "")
#guard run (intRes gAB (dCmp "strcmp") "call i32 @strcmp(ptr @b, ptr @a)") == ("ret 1", "")
#guard run (intRes gAB (dCmp "strcmp") "call i32 @strcmp(ptr @a, ptr @a)") == ("ret 0", "")
-- `strcoll` in the "C" locale is `strcmp`.
#guard run (intRes gAB (dCmp "strcoll") "call i32 @strcoll(ptr @b, ptr @a)") == ("ret 1", "")
-- The bytes compare as `unsigned char`: 0x80 is above 0x01.
#guard run (intRes "@a = private constant [1 x i8] c\"\\80\"
@b = private constant [1 x i8] c\"\\01\"" (dCmpN "memcmp")
  "call i32 @memcmp(ptr @a, ptr @b, i64 1)") == ("ret 1", "")
-- A string before a longer one it starts.
#guard run (intRes "@a = private constant [3 x i8] c\"ab\\00\"
@b = private constant [4 x i8] c\"abc\\00\"" (dCmp "strcmp")
  "call i32 @strcmp(ptr @a, ptr @b)") == ("ret 4294967295", "")
-- `bcmp`: zero when equal, any nonzero value otherwise (1 at the zero oracle).
#guard run (intRes gAB (dCmpN "bcmp") "call i32 @bcmp(ptr @a, ptr @b, i64 3)") == ("ret 1", "")
#guard run (intRes gAB (dCmpN "bcmp") "call i32 @bcmp(ptr @a, ptr @b, i64 2)") == ("ret 0", "")
-- The value for another environment answer keeps the sign and is not -1, 0, 1 (`cmpVal`).
#guard Libc.cmpVal .lt 5 == .int 32 (.val (BitVec.ofInt 32 (-6)))
#guard Libc.cmpVal .gt 5 == .int 32 (.val 6#32)
#guard Libc.cmpVal .eq 5 == .int 32 (.val 0#32)
#guard Libc.bcmpVal false 0 == .int 32 (.val 1#32)
#guard (List.range 64).all fun k =>
  match Libc.cmpVal .lt (k * 33554467), Libc.cmpVal .gt (k * 33554467) with
  | .int 32 (.val x), .int 32 (.val y) => x.toInt < 0 && 0 < y.toInt
  | _, _ => false

/-! ## L02: `memcmp` reads both arrays whole -/

-- The objects differ in their first byte and one of them is shorter than `n`: UB, although the
-- result is decided at byte 0 (C17 7.24.4.1p2; LLVM's `dereferenceable(n)`).
def memcmpShort : String := intRes "@a = private constant [2 x i8] c\"xa\"
@b = private constant [8 x i8] c\"yyyyyyyy\"" (dCmpN "memcmp")
  "call i32 @memcmp(ptr @a, ptr @b, i64 4)"
#guard (run memcmpShort).1 == "ub"
-- Both hold `n` bytes: defined.
#guard run (intRes "@a = private constant [4 x i8] c\"xaaa\"
@b = private constant [8 x i8] c\"yyyyyyyy\"" (dCmpN "memcmp")
  "call i32 @memcmp(ptr @a, ptr @b, i64 4)") == ("ret 4294967295", "")
-- An uninitialised byte past the first difference is read too: UB.
def memcmpUninit : String := "
@z = private constant [4 x i8] zeroinitializer
declare ptr @malloc(i64)
declare i32 @memcmp(ptr, ptr, i64)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  store i8 1, ptr %p
  %r = call i32 @memcmp(ptr %p, ptr @z, i64 4)
  ret i32 %r
}"
#guard (run memcmpUninit).1 == "ub"
-- `bcmp` reads the same way.
#guard (run (intRes "@a = private constant [2 x i8] c\"xa\"
@b = private constant [8 x i8] c\"yyyyyyyy\"" (dCmpN "bcmp")
  "call i32 @bcmp(ptr @a, ptr @b, i64 4)")).1 == "ub"
-- A null pointer is UB even for a zero length (C17 7.24.1p2).
#guard (run (intRes gAB (dCmpN "memcmp") "call i32 @memcmp(ptr null, ptr @a, i64 0)")).1 == "ub"
#guard run (intRes gAB (dCmpN "memcmp") "call i32 @memcmp(ptr @b, ptr @a, i64 0)") ==
  ("ret 0", "")

/-! ## L03: `strncmp`, `memchr`, `strnlen` stop at the byte that decides -/

-- `@a` has no NUL and ends after the first difference: defined.
def gShort : String := "@a = private constant [2 x i8] c\"ab\"
@b = private constant [3 x i8] c\"ac\\00\""
#guard run (intRes gShort (dCmpN "strncmp") "call i32 @strncmp(ptr @a, ptr @b, i64 10)") ==
  ("ret 4294967295", "")
-- Stops at the NUL: the equal strings compare equal whatever `n`.
#guard run (intRes gAB (dCmpN "strncmp") "call i32 @strncmp(ptr @a, ptr @a, i64 100)") ==
  ("ret 0", "")
-- Stops at `n`.
#guard run (intRes gAB (dCmpN "strncmp") "call i32 @strncmp(ptr @a, ptr @b, i64 2)") ==
  ("ret 0", "")
-- No difference and no NUL before the end of `@a`: UB.
#guard (run (intRes "@a = private constant [2 x i8] c\"ab\"
@b = private constant [3 x i8] c\"ab\\00\"" (dCmpN "strncmp")
  "call i32 @strncmp(ptr @a, ptr @b, i64 10)")).1 == "ub"
-- `strncasecmp` stops as `strncmp`, comparing the lower-case bytes.
#guard run (intRes "@a = private constant [2 x i8] c\"AB\"
@b = private constant [3 x i8] c\"aC\\00\"" (dCmpN "strncasecmp")
  "call i32 @strncasecmp(ptr @a, ptr @b, i64 10)") == ("ret 4294967295", "")
-- `memchr` stops at the match: the object ends before `n`.
def gS3 : String := "@s = private constant [3 x i8] c\"abc\""
#guard run (ptrIs gS3 (dChrN "memchr") "call ptr @memchr(ptr @s, i32 98, i64 100)" (some 1)) ==
  ("ret 1", "")
-- `c` converted to `unsigned char`: 354 is 98.
#guard run (ptrIs gS3 (dChrN "memchr") "call ptr @memchr(ptr @s, i32 354, i64 3)" (some 1)) ==
  ("ret 1", "")
#guard run (ptrIs gS3 (dChrN "memchr") "call ptr @memchr(ptr @s, i32 120, i64 3)" none) ==
  ("ret 1", "")
#guard (run (ptrIs gS3 (dChrN "memchr") "call ptr @memchr(ptr @s, i32 120, i64 4)" none)).1 ==
  "ub"
-- `strnlen` stops at `maxlen`, or at the NUL.
def dNlen : String := "declare i64 @strnlen(ptr, i64)"
#guard run (sizeRes gS3 dNlen "call i64 @strnlen(ptr @s, i64 3)") == ("ret 3", "")
#guard run (sizeRes gS3 dNlen "call i64 @strnlen(ptr @s, i64 0)") == ("ret 0", "")
#guard run (sizeRes gAB dNlen "call i64 @strnlen(ptr @a, i64 100)") == ("ret 3", "")
#guard (run (sizeRes gS3 dNlen "call i64 @strnlen(ptr @s, i64 4)")).1 == "ub"
-- `rawmemchr` stops at the match; past the object without one, UB.
#guard run (ptrIs gS3 (dChr "rawmemchr") "call ptr @rawmemchr(ptr @s, i32 99)" (some 2)) ==
  ("ret 1", "")
#guard (run (ptrIs gS3 (dChr "rawmemchr") "call ptr @rawmemchr(ptr @s, i32 100)" none)).1 ==
  "ub"
-- A byte read uninitialised before the stop is UB.
#guard (run "
declare ptr @malloc(i64)
declare ptr @memchr(ptr, i32, i64)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  %r = call ptr @memchr(ptr %p, i32 0, i64 4)
  ret i32 0
}").1 == "ub"

/-! ## L04: a string argument must be terminated within its object -/

-- The result is decided at byte 0, but `@a` has no NUL: UB.
def gNoNul : String := "@a = private constant [2 x i8] c\"ab\"
@b = private constant [2 x i8] c\"x\\00\"
@s = private constant [2 x i8] c\"ab\""
#guard (run (intRes gNoNul (dCmp "strcmp") "call i32 @strcmp(ptr @a, ptr @b)")).1 == "ub"
#guard (run (ptrIs gNoNul (dChr "strchr") "call ptr @strchr(ptr @s, i32 97)" (some 0))).1 == "ub"
#guard (run (sizeRes gNoNul "declare i64 @strspn(ptr, ptr)"
  "call i64 @strspn(ptr @a, ptr @b)")).1 == "ub"
#guard (run (sizeRes gNoNul "declare i64 @strcspn(ptr, ptr)"
  "call i64 @strcspn(ptr @a, ptr @b)")).1 == "ub"
#guard (run (intRes gNoNul (dCmp "strcasecmp") "call i32 @strcasecmp(ptr @b, ptr @a)")).1 == "ub"

/-! ## The searches' results -/

def gHello : String := "@s = private constant [6 x i8] c\"hello\\00\"
@n = private constant [3 x i8] c\"ll\\00\"
@e = private constant [1 x i8] zeroinitializer
@x = private constant [3 x i8] c\"xz\\00\"
@v = private constant [3 x i8] c\"ol\\00\""
#guard run (ptrIs gHello (dChr "strchr") "call ptr @strchr(ptr @s, i32 108)" (some 2)) ==
  ("ret 1", "")
-- The NUL is part of the string.
#guard run (ptrIs gHello (dChr "strchr") "call ptr @strchr(ptr @s, i32 0)" (some 5)) ==
  ("ret 1", "")
#guard run (ptrIs gHello (dChr "strchr") "call ptr @strchr(ptr @s, i32 122)" none) == ("ret 1", "")
#guard run (ptrIs gHello (dChr "strrchr") "call ptr @strrchr(ptr @s, i32 108)" (some 3)) ==
  ("ret 1", "")
#guard run (ptrIs gHello (dChr "strrchr") "call ptr @strrchr(ptr @s, i32 0)" (some 5)) ==
  ("ret 1", "")
#guard run (ptrIs gHello (dChr "strchrnul") "call ptr @strchrnul(ptr @s, i32 122)" (some 5)) ==
  ("ret 1", "")
#guard run (ptrIs gHello (dChrN "memrchr") "call ptr @memrchr(ptr @s, i32 108, i64 6)" (some 3))
  == ("ret 1", "")
#guard run (ptrIs gHello (dCmp "strstr" |>.replace "i32" "ptr") "call ptr @strstr(ptr @s, ptr @n)"
  (some 2)) == ("ret 1", "")
#guard run (ptrIs gHello (dCmp "strstr" |>.replace "i32" "ptr") "call ptr @strstr(ptr @s, ptr @e)"
  (some 0)) == ("ret 1", "")
#guard run (ptrIs gHello (dCmp "strstr" |>.replace "i32" "ptr") "call ptr @strstr(ptr @s, ptr @x)"
  none) == ("ret 1", "")
#guard run (ptrIs gHello (dCmp "strpbrk" |>.replace "i32" "ptr") "call ptr @strpbrk(ptr @s, ptr @v)"
  (some 2)) == ("ret 1", "")
#guard run (sizeRes gHello "declare i64 @strspn(ptr, ptr)" "call i64 @strspn(ptr @s, ptr @v)") ==
  ("ret 0", "")
#guard run (sizeRes gHello "declare i64 @strcspn(ptr, ptr)" "call i64 @strcspn(ptr @s, ptr @v)") ==
  ("ret 2", "")
#guard run (intRes "@a = private constant [4 x i8] c\"AbC\\00\"
@b = private constant [4 x i8] c\"aBc\\00\"" (dCmp "strcasecmp")
  "call i32 @strcasecmp(ptr @a, ptr @b)") == ("ret 0", "")

/-! ## The `captures` bar

`@leak` keeps its `captures(none)` argument in a slot of 16 bytes whose last 8 are zero, and reads
the slot with a library function that computes its result from the bytes' values: the address
bits of the pointer, which `captures(none)` keeps private. The call is `unsupported`, as an
integer load of the slot is; without `captures(none)` it is defined. -/

def leakVia (decl call : String) (caps : Bool := true) : String := s!"
@z = private constant [16 x i8] zeroinitializer
{decl}
define void @leak(ptr {if caps then "captures(none) " else ""}%p) noinline \{
  %slot = alloca [2 x i64]
  %hi = getelementptr i8, ptr %slot, i64 8
  store i64 0, ptr %hi
  store ptr %p, ptr %slot
  %r = {call}
  ret void
}
define i32 @main() \{
  %p = alloca i32
  call void @leak(ptr %p)
  ret i32 0
}"

def barCases : List (String × String) :=
  [("declare i64 @strlen(ptr)", "call i64 @strlen(ptr %slot)"),
   ("declare i32 @memcmp(ptr, ptr, i64)", "call i32 @memcmp(ptr %slot, ptr @z, i64 8)"),
   ("declare i32 @strcmp(ptr, ptr)", "call i32 @strcmp(ptr %slot, ptr @z)"),
   ("declare ptr @memchr(ptr, i32, i64)", "call ptr @memchr(ptr %slot, i32 1, i64 8)"),
   ("declare ptr @strchr(ptr, i32)", "call ptr @strchr(ptr %slot, i32 1)"),
   ("declare i64 @strnlen(ptr, i64)", "call i64 @strnlen(ptr %slot, i64 16)")]

#guard barCases.all fun (d, c) => (run (leakVia d c)).1.startsWith "unsupported: the address"
#guard barCases.all fun (d, c) => (run (leakVia d c false)).1 == "ret 0"
-- `memcpy` copies the bytes verbatim and reads no address: not barred.
#guard (run (leakVia "declare ptr @memcpy(ptr, ptr, i64)"
  "call ptr @memcpy(ptr %hi, ptr %slot, i64 8)")).1 == "ret 0"

/-! ## Attribute rows (`Fn.argEffect`) -/

-- A search returns a pointer based on its first argument: `captures(none)` there is a false claim.
#guard ubHas (ptrIs gHello "declare ptr @strchr(ptr captures(none), i32)"
  "call ptr @strchr(ptr @s, i32 108)" (some 2)) "captures"
-- The second argument is only read: `captures(none)` is met.
#guard run (ptrIs gHello "declare ptr @strstr(ptr, ptr captures(none))"
  "call ptr @strstr(ptr @s, ptr @n)" (some 2)) == ("ret 1", "")
-- A reader reads through its pointers: `writeonly` is a false claim.
#guard ubHas (intRes gAB "declare i32 @strcmp(ptr writeonly, ptr)"
  "call i32 @strcmp(ptr @a, ptr @b)") "writeonly"

end LLVM2Lean.Tests.IR.Sem.StrRead
