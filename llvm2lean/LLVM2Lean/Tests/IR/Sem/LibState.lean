import LLVM2Lean.Tests.IR.Sem.Start

/-!
# Tests of the C library's state (`LLVM2Lean/IR/Sem/Libc/LibState.lean`)

`strtok`, `strtok_r`, `__strtok_r` and `strerror` on whole programs linked by the start link
(`Start.link`): a sequence of searches and what it writes, the saved pointer at the end of a
string, a null first argument with nothing saved (UB), a write into a string literal, `restrict`,
`captures(none)` on the kept argument (ledger row L17's saved pointer keeps it), the `captures`
bar, `strerror`'s texts and their lifetime (ledger row L14), the link objects, and the attribute
rows. A run's `ret` prints the `i32` result unsigned.
-/

namespace LLVM2Lean.Tests.IR.Sem.LibState

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend LLVM2Lean.Tests.IR.Sem.Start

/-! ## A sequence of searches -/

/-- Four searches of `"a,bb,,c"` for `","`, with `strtok` (`decl`/`call` its declaration and the
call's arguments after the string and the delimiters): bit 0, the first token is the string's
start; bit 1, the second is at 2; bit 2, the third at 6, past the run of two delimiters; bit 3, the
fourth is null; bit 4, the comma at 1 is a NUL now; bit 5, the one at 4; bit 6, the one at 5 is
still a comma (a leading delimiter is skipped, not written); bit 7, a fifth search is null too. -/
def seq (fn : String := "strtok") (decl : String := "declare ptr @strtok(ptr, ptr)")
    (extra pre : String := "") : String := s!"
@s = private global [8 x i8] c\"a,bb,,c\\00\"
@d = private constant [2 x i8] c\",\\00\"
{decl}
define i32 @main() \{
{pre}
  %t1 = call ptr @{fn}(ptr @s, ptr @d{extra})
  %t2 = call ptr @{fn}(ptr null, ptr @d{extra})
  %t3 = call ptr @{fn}(ptr null, ptr @d{extra})
  %t4 = call ptr @{fn}(ptr null, ptr @d{extra})
  %t5 = call ptr @{fn}(ptr null, ptr @d{extra})
  %e1 = icmp eq ptr %t1, @s
  %p2 = getelementptr i8, ptr @s, i64 2
  %e2 = icmp eq ptr %t2, %p2
  %p6 = getelementptr i8, ptr @s, i64 6
  %e3 = icmp eq ptr %t3, %p6
  %e4 = icmp eq ptr %t4, null
  %q1 = getelementptr i8, ptr @s, i64 1
  %c1 = load i8, ptr %q1
  %e5 = icmp eq i8 %c1, 0
  %q4 = getelementptr i8, ptr @s, i64 4
  %c4 = load i8, ptr %q4
  %e6 = icmp eq i8 %c4, 0
  %q5 = getelementptr i8, ptr @s, i64 5
  %c5 = load i8, ptr %q5
  %e7 = icmp eq i8 %c5, 44
  %e8 = icmp eq ptr %t5, null
  %b1 = zext i1 %e1 to i32
  %b2 = zext i1 %e2 to i32
  %b3 = zext i1 %e3 to i32
  %b4 = zext i1 %e4 to i32
  %b5 = zext i1 %e5 to i32
  %b6 = zext i1 %e6 to i32
  %b7 = zext i1 %e7 to i32
  %b8 = zext i1 %e8 to i32
  %s2 = shl i32 %b2, 1
  %s3 = shl i32 %b3, 2
  %s4 = shl i32 %b4, 3
  %s5 = shl i32 %b5, 4
  %s6 = shl i32 %b6, 5
  %s7 = shl i32 %b7, 6
  %s8 = shl i32 %b8, 7
  %r1 = or i32 %b1, %s2
  %r2 = or i32 %r1, %s3
  %r3 = or i32 %r2, %s4
  %r4 = or i32 %r3, %s5
  %r5 = or i32 %r4, %s6
  %r6 = or i32 %r5, %s7
  %r7 = or i32 %r6, %s8
  ret i32 %r7
}"

#guard runProg (seq) == "ret 255"
-- `strtok_r` and `__strtok_r` keep the same place in the caller's `*saveptr`.
def declR (fn : String) : String := s!"declare ptr @{fn}(ptr, ptr, ptr)"
def preR : String := "  %sp = alloca ptr"
#guard runProg (seq "strtok_r" (declR "strtok_r") ", ptr %sp" preR) == "ret 255"
#guard runProg (seq "__strtok_r" (declR "__strtok_r") ", ptr %sp" preR) == "ret 255"

/-! ## What is UB -/

/-- `main` calls `strtok(s, d)` once, with the operands `s` and `d`, after `pre`. -/
def once (s d : String) (globals pre : String := "") : String := s!"
{globals}
declare ptr @strtok(ptr, ptr)
define i32 @main() \{
{pre}
  %t = call ptr @strtok(ptr {s}, ptr {d})
  ret i32 0
}"

def dComma : String := "@d = private constant [2 x i8] c\",\\00\""

-- A null first argument with no string saved: UB (C17 7.24.5.8p2).
#guard runProg (once "null" "@d" dComma) == "ub"
-- A token a delimiter ends in a string literal: the NUL is a write into a constant, UB. A token
-- the NUL ends writes nothing.
#guard runProg (once "@s" "@d" (dComma ++ "\n@s = private constant [4 x i8] c\"a,b\\00\"")) == "ub"
#guard runProg (once "@s" "@d" (dComma ++ "\n@s = private constant [4 x i8] c\"abc\\00\"")) ==
  "ret 0"
-- A string without its NUL in its object: UB, as for `strlen`.
#guard runProg (once "@s" "@d" (dComma ++ "\n@s = private global [3 x i8] c\"abc\"")) == "ub"
-- `restrict`: the NUL written at 1 is a byte of the delimiters `",b"`: UB. Delimiters that end
-- before it are not.
#guard runProg (once "@s" "%d" "@s = private global [4 x i8] c\"a,b\\00\""
  "  %d = getelementptr i8, ptr @s, i64 1") == "ub"
#guard runProg (once "@s" "@d" (dComma ++ "\n@s = private global [4 x i8] c\"a,b\\00\"")) ==
  "ret 0"

/-- `main` calls `strtok_r(null, d, sp)` with `*sp` set by `pre`. -/
def onceR (pre : String) : String := s!"
{dComma}
declare ptr @strtok_r(ptr, ptr, ptr)
define i32 @main() \{
  %sp = alloca ptr
{pre}
  %t = call ptr @strtok_r(ptr null, ptr @d, ptr %sp)
  ret i32 0
}"

-- `strtok_r` with a null string: a null `*saveptr` and an uninitialised one are UB.
#guard runProg (onceR "  store ptr null, ptr %sp") == "ub"
#guard runProg (onceR "") == "ub"

/-! ## The kept argument and the `captures` bar -/

-- `strtok` keeps its first argument after the call: `captures(none)` on it is a false claim,
-- UB; on the delimiters it holds.
#guard runProg (seq (decl := "declare ptr @strtok(ptr captures(none), ptr)")) == "ub"
#guard runProg (seq (decl := "declare ptr @strtok(ptr, ptr captures(none))")) == "ret 255"
#guard runProg (seq "strtok_r" "declare ptr @strtok_r(ptr captures(none), ptr, ptr)"
  ", ptr %sp" preR) == "ub"
#guard ((Libc.Fn.argEffect (.libState .strtok) 0).breaks { captures := .none }).isSome

/-- `@leak` keeps its `captures(none)` argument in a slot of 16 bytes whose last 8 are zero, and
splits the slot at no delimiter: the search reads the address bits of the pointer, which
`captures(none)` keeps private. The call is `unsupported`; without `captures(none)` it is
defined. -/
def leak (caps : Bool) : String := s!"
@d = private constant [1 x i8] zeroinitializer
declare ptr @strtok(ptr, ptr)
define void @leak(ptr {if caps then "captures(none) " else ""}%p) noinline \{
  %slot = alloca [2 x i64]
  %hi = getelementptr i8, ptr %slot, i64 8
  store i64 0, ptr %hi
  store ptr %p, ptr %slot
  %r = call ptr @strtok(ptr %slot, ptr @d)
  ret void
}
define i32 @main() \{
  %p = alloca i32
  call void @leak(ptr %p)
  ret i32 0
}"

#guard (runProg (leak true)).startsWith "unsupported"
#guard runProg (leak false) == "ret 0"

/-! ## `strerror`

glibc's texts (the stated fact `strerror-glibc-text`), each in a fresh block that the next call
frees (ledger row L14). -/

/-- `main` returns `strcmp(strerror(n), text) == 0`. -/
def errText (n : Int) (text : String) : String := s!"
@t = private constant [{text.utf8ByteSize + 1} x i8] c\"{text}\\00\"
declare ptr @strerror(i32)
declare i32 @strcmp(ptr, ptr)
define i32 @main() \{
  %m = call ptr @strerror(i32 {n})
  %c = call i32 @strcmp(ptr %m, ptr @t)
  %e = icmp eq i32 %c, 0
  %r = zext i1 %e to i32
  ret i32 %r
}"

-- glibc's texts, by default.
#guard runProg (errText 0 "Success") == "ret 1"
#guard runProg (errText 2 "No such file or directory") == "ret 1"
#guard runProg (errText 12 "Cannot allocate memory") == "ret 1"
#guard runProg (errText 133 "Memory page has hardware error") == "ret 1"
-- A number glibc names no message for (a gap, past the last, negative): "Unknown error N".
#guard runProg (errText 41 "Unknown error 41") == "ret 1"
#guard runProg (errText 134 "Unknown error 134") == "ret 1"
#guard runProg (errText (-1) "Unknown error -1") == "ret 1"
#guard runProg (errText (-2147483648) "Unknown error -2147483648") == "ret 1"

/-- `main` calls `strerror(1)` (`%m`), then `strerror(2)` (`%n`), then, after `pre`, loads the
first byte through `which` and returns it. -/
def errKeep (which : String) (pre : String := "") : String := s!"
declare ptr @strerror(i32)
define i32 @main() \{
  %m = call ptr @strerror(i32 1)
  %n = call ptr @strerror(i32 2)
  {pre}
  %b = load i8, ptr {which}
  %r = zext i8 %b to i32
  ret i32 %r
}"

-- The last result is readable: `N`.
#guard runProg (errKeep "%n") == "ret 78"
-- An earlier one is freed by the later call: a read or a write through it is UB (L14).
#guard runProg (errKeep "%m") == "ub"
#guard runProg (errKeep "%n" "store i8 0, ptr %m") == "ub"
-- A write through the last result is UB too (C17 7.24.6.2p4): the block is read-only to the
-- program (`Fam.libRO`).
#guard runProg (errKeep "%n" "store i8 0, ptr %n") == "ub"

/-- `main` frees a `strerror` result: UB, a block of the C library's own read-only family, which
no deallocation function of the program matches (C17 7.22.3.3p2). -/
def errFree : String := "
declare ptr @strerror(i32)
declare void @free(ptr)
define i32 @main() {
  %m = call ptr @strerror(i32 1)
  call void @free(ptr %m)
  ret i32 0
}"

#guard runProg errFree == "ub"

/-! glibc 2.39's `strerror` on 0 to 135, run with `strerrorname_np` (Ubuntu's `2.39-0ubuntu8.9`,
x86-64): the numbers it names, the gaps 41 and 58, nothing past 133. Spot checks of `errMsgs`
against that run, and of the bytes `errText` gives. -/
#guard Libc.errMsgs.length == 132
#guard (Libc.errMsgs.map (·.1)) == ((List.range 134).filter (· ∉ [41, 58]))
#guard Libc.errMsgs.lookup 35 == some "Resource deadlock avoided"
#guard Libc.errMsgs.lookup 81 == some ".lib section in a.out corrupted"
#guard Libc.errMsgs.lookup 109 == some "Too many references: cannot splice"
#guard Libc.errText 0 == "Success".toUTF8.toList ++ [0]
#guard Libc.errText 58 == "Unknown error 58".toUTF8.toList ++ [0]
#guard Libc.errText (2 ^ 32 - 5) == "Unknown error -5".toUTF8.toList ++ [0]

/-! ## The link objects, and modules the link has not seen -/

-- `strtok`'s saved pointer and `strerror`'s last result, local to the linked module.
#guard ((linked (seq)).map fun lm => lm.globals.toList.map (·.name)) ==
  some ["s", "d", "__llvm2lean.strtok"]
#guard ((linked (seq)).map fun lm => lm.localGlobals.contains 2) == some true
#guard ((linked (errText 2 "x")).map fun lm => (lm.globals.toList.map (·.name)).getLast?) ==
  some (some "__llvm2lean.strerror")
-- `strtok_r` needs no link object.
#guard ((linked (seq "strtok_r" (declR "strtok_r") ", ptr %sp" preR)).map
  fun lm => lm.globals.size) == some 2
-- Unlinked, there is no saved pointer and no last result.
#guard (runMain (seq)).startsWith "unsupported: strtok: its saved pointer is the start link's"
#guard (runMain (errText 2 "x")).startsWith
  "unsupported: strerror: its last result is the start link's"

/-! ## The attribute rows -/

/-- The effect of library-state function `op` through its argument `i`. -/
def eff (op : Libc.LibStateFn) (i : Nat) : Libc.ArgEffect := Libc.Fn.argEffect (.libState op) i

#guard (eff .strtok 0).kept && (eff .strtok 0).writes && (eff .strtok 0).returned
#guard !(eff .strtok 1).kept && (eff .strtok 1).reads
#guard (eff .strtokR 0).kept && (eff .strtokR 2).writes && !(eff .strtokR 2).kept
#guard (Libc.Fn.libState .strtok).effects.inaccessiblemem == .readwrite
#guard (Libc.Fn.libState .strtokR).effects.inaccessiblemem == .none
#guard (Libc.Fn.libState .strerror).effects.inaccessiblemem == .readwrite
#guard (Libc.Fn.libState .strerror).effects.other == .none
#guard (Libc.Fn.libState .strerror).maySync
#guard (Libc.Fn.libState .strerror).effects.argmem == .none &&
  (Libc.Fn.libState .strerror).effects.other == .none
#guard !(Libc.Fn.libState .strtok).maySync && !(Libc.Fn.libState .strerror).usesErrno
#guard Libc.Fn.ofName? "__strtok_r" == some (.libState .strtokRInternal)
#guard Libc.Fn.ofName? "strerror" == some (.libState .strerror)

end LLVM2Lean.Tests.IR.Sem.LibState
