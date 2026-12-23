import LLVM2Lean.Tests.IR.Sem.StrWrite

/-!
# Tests of the fortified names (`LLVM2Lean/IR/Sem/Libc/Fortify.lean`)

Whole programs run through the fuelled driver at the zero oracle (`Tests.IR.Sem.Libc.run`). The
guards pin the names and prototypes (the base function's, then `destlen`, as TargetLibraryInfo
reads them), the base built-in's run within `destlen`, UB for a reach past `destlen` from every
name, `__memccpy_chk`'s abort for a bound its copy never reaches (and UB for it under
`willreturn`), the base call's own UB within `destlen`, the `captures` bar before the abort, and the
attribute rows, which are the base function's.
-/

namespace LLVM2Lean.Tests.IR.Sem.Fortify

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend LLVM2Lean.Tests.IR.Sem.Libc
open LLVM2Lean.Tests.IR.Sem.StrRead (leakVia)
open LLVM2Lean.Tests.IR.Sem.StrWrite (prog dst8 byteAt retIs gHello gAb dstAb gNoNul)

/-! ## Names, prototypes, attributes -/

-- Twelve names, each the built-in `.chk op`, at a prototype TargetLibraryInfo recognises.
#guard Libc.ChkFn.all.length == 12
#guard Libc.ChkFn.all.all fun op => Libc.Fn.ofName? op.name == some (.chk op)
#guard Libc.ChkFn.all.all fun op => StdLib.tliRecognises op.name op.ty
#guard Libc.ChkFn.all.all fun op => StdLib.isCName op.name
-- `__snprintf_chk` and the other formatted outputs have no base built-in: not built-ins.
#guard ["__snprintf_chk", "__sprintf_chk", "__vsnprintf_chk", "__strlcpy_chk", "__bzero_chk"].all
  fun n => (Libc.Fn.ofName? n).isNone
-- A declaration without `destlen` is not the built-in.
#guard (Decl.builtin? { name := "__strcpy_chk", ty := ⟨[.ptr, .ptr], .ptr, false⟩ }).isNone

-- The attributes are the base function's: each argument's effect, and the location kinds.
#guard Libc.ChkFn.all.all fun op => (List.range 5).all fun i =>
  let a := Libc.Fn.argEffect (.chk op) i
  let b := Libc.Fn.argEffect op.base i
  a.reads == b.reads && a.writes == b.writes && a.returned == b.returned
#guard Libc.ChkFn.all.all fun op => Libc.Fn.effects (.chk op) == Libc.Fn.effects op.base
#guard Libc.ChkFn.all.all fun op =>
  !Libc.Fn.maySync (.chk op) && !Libc.Fn.usesErrno (.chk op) && !Libc.Fn.endsRun (.chk op)

/-! ## Within `destlen`: the base built-in -/

def dChk (f : String) (params : String) : String := s!"declare ptr @{f}({params})"

#guard run (prog gHello (dChk "__memcpy_chk" "ptr, ptr, i64, i64") s!"{dst8}\n\
  %r = call ptr @__memcpy_chk(ptr %d, ptr @s, i64 4, i64 8)\n  {byteAt 3}") == ("ret 108", "")
#guard run (prog gHello (dChk "__memmove_chk" "ptr, ptr, i64, i64") s!"{dst8}\n\
  %r = call ptr @__memmove_chk(ptr %d, ptr @s, i64 4, i64 4)\n  {retIs (some 0)}") == ("ret 1", "")
#guard run (prog gHello (dChk "__mempcpy_chk" "ptr, ptr, i64, i64") s!"{dst8}\n\
  %r = call ptr @__mempcpy_chk(ptr %d, ptr @s, i64 4, i64 8)\n  {retIs (some 4)}") == ("ret 1", "")
#guard run (prog "" (dChk "__memset_chk" "ptr, i32, i64, i64") s!"{dst8}\n\
  %r = call ptr @__memset_chk(ptr %d, i32 0, i64 4, i64 8)\n  {byteAt 3}") == ("ret 0", "")
-- `strcpy` reaches the string and its NUL: 6 bytes fit a `destlen` of 6.
#guard run (prog gHello (dChk "__strcpy_chk" "ptr, ptr, i64") s!"{dst8}\n\
  %r = call ptr @__strcpy_chk(ptr %d, ptr @s, i64 6)\n  {byteAt 4}") == ("ret 111", "")
#guard run (prog gHello (dChk "__stpcpy_chk" "ptr, ptr, i64") s!"{dst8}\n\
  %r = call ptr @__stpcpy_chk(ptr %d, ptr @s, i64 8)\n  {retIs (some 5)}") == ("ret 1", "")
#guard run (prog gAb (dChk "__strncpy_chk" "ptr, ptr, i64, i64") s!"{dst8}\n\
  %r = call ptr @__strncpy_chk(ptr %d, ptr @s, i64 6, i64 6)\n  {byteAt 5}") == ("ret 0", "")
#guard run (prog gAb (dChk "__stpncpy_chk" "ptr, ptr, i64, i64") s!"{dst8}\n\
  %r = call ptr @__stpncpy_chk(ptr %d, ptr @s, i64 6, i64 6)\n  {retIs (some 2)}") == ("ret 1", "")
-- `strcat` reaches both strings and the NUL: 2 + 5 + 1 bytes.
#guard run (prog gHello (dChk "__strcat_chk" "ptr, ptr, i64") s!"{dstAb}\n\
  %r = call ptr @__strcat_chk(ptr %d, ptr @s, i64 8)\n  {byteAt 6}") == ("ret 111", "")
-- `strncat` with `n = 2`: 2 + 2 + 1 bytes.
#guard run (prog gHello (dChk "__strncat_chk" "ptr, ptr, i64, i64") s!"{dstAb}\n\
  %r = call ptr @__strncat_chk(ptr %d, ptr @s, i64 2, i64 5)\n  {byteAt 3}") == ("ret 101", "")
#guard run (prog gHello "declare i64 @__strlen_chk(ptr, i64)"
  "  %r = call i64 @__strlen_chk(ptr @s, i64 6)\n  %t = trunc i64 %r to i32\n  ret i32 %t") ==
  ("ret 5", "")
-- An unknown object size, `(size_t)-1`, checks nothing.
#guard run (prog gHello (dChk "__memcpy_chk" "ptr, ptr, i64, i64") s!"{dst8}\n\
  %r = call ptr @__memcpy_chk(ptr %d, ptr @s, i64 6, i64 -1)\n  {byteAt 5}") == ("ret 0", "")

/-! ## Past `destlen`: UB, though the library aborts -/

-- Every name, one byte past `destlen`, the destination's object large enough: UB from the check.
def overCases : List String :=
  [s!"{dChk "__memcpy_chk" "ptr, ptr, i64, i64"}|{dst8}\n  \
      %r = call ptr @__memcpy_chk(ptr %d, ptr @s, i64 5, i64 4)",
   s!"{dChk "__memmove_chk" "ptr, ptr, i64, i64"}|{dst8}\n  \
      %r = call ptr @__memmove_chk(ptr %d, ptr @s, i64 5, i64 4)",
   s!"{dChk "__mempcpy_chk" "ptr, ptr, i64, i64"}|{dst8}\n  \
      %r = call ptr @__mempcpy_chk(ptr %d, ptr @s, i64 5, i64 4)",
   s!"{dChk "__memset_chk" "ptr, i32, i64, i64"}|{dst8}\n  \
      %r = call ptr @__memset_chk(ptr %d, i32 0, i64 5, i64 4)",
   s!"{dChk "__strcpy_chk" "ptr, ptr, i64"}|{dst8}\n  \
      %r = call ptr @__strcpy_chk(ptr %d, ptr @s, i64 5)",
   s!"{dChk "__stpcpy_chk" "ptr, ptr, i64"}|{dst8}\n  \
      %r = call ptr @__stpcpy_chk(ptr %d, ptr @s, i64 5)",
   s!"{dChk "__strncpy_chk" "ptr, ptr, i64, i64"}|{dst8}\n  \
      %r = call ptr @__strncpy_chk(ptr %d, ptr @s, i64 3, i64 2)",
   s!"{dChk "__stpncpy_chk" "ptr, ptr, i64, i64"}|{dst8}\n  \
      %r = call ptr @__stpncpy_chk(ptr %d, ptr @s, i64 3, i64 2)",
   s!"{dChk "__strcat_chk" "ptr, ptr, i64"}|{dstAb}\n  \
      %r = call ptr @__strcat_chk(ptr %d, ptr @s, i64 7)",
   s!"{dChk "__strncat_chk" "ptr, ptr, i64, i64"}|{dstAb}\n  \
      %r = call ptr @__strncat_chk(ptr %d, ptr @s, i64 2, i64 4)",
   s!"{dChk "__memccpy_chk" "ptr, ptr, i32, i64, i64"}|{dst8}\n  \
      %r = call ptr @__memccpy_chk(ptr %d, ptr @s, i32 122, i64 6, i64 5)",
   "declare i64 @__strlen_chk(ptr, i64)|  %r = call i64 @__strlen_chk(ptr @s, i64 5)"]

def overProg (c : String) : String :=
  match c.splitOn "|" with
  | [d, b] => prog gHello d s!"{b}\n  ret i32 0"
  | _ => ""

#guard overCases.all fun c => ubHas (overProg c) "past destlen"
#guard overCases.length == 12

/-! ## A bound the call never reaches: `__memccpy_chk` aborts -/

def dCcpyChk : String := dChk "__memccpy_chk" "ptr, ptr, i32, i64, i64"

-- `n` within `destlen`: `memccpy`'s call.
#guard run (prog gHello dCcpyChk s!"{dst8}\n\
  %r = call ptr @__memccpy_chk(ptr %d, ptr @s, i32 108, i64 6, i64 8)\n  {retIs (some 3)}") ==
  ("ret 1", "")
-- `n = 6` past `destlen = 4`, the copy stopping after 3 bytes: the library aborts, nothing written.
#guard run (prog gHello dCcpyChk s!"{dst8}\n\
  %r = call ptr @__memccpy_chk(ptr %d, ptr @s, i32 108, i64 6, i64 4)\n  ret i32 0") == ("trap", "")
-- The same call declared `willreturn`: UB, as `abort` is.
#guard (run (prog gHello "declare ptr @__memccpy_chk(ptr, ptr, i32, i64, i64) willreturn"
  s!"{dst8}\n  %r = call ptr @__memccpy_chk(ptr %d, ptr @s, i32 108, i64 6, i64 4)\n  ret i32 0")).1
  == "ub"
-- The base call's UB comes before the abort: here its write of the 3 bytes up to the `l` into a
-- constant (`@ro`), which `memccpy` itself makes UB.
#guard (run (prog (gHello ++ "\n@ro = private constant [3 x i8] zeroinitializer") dCcpyChk
  s!"{dst8}\n  %r = call ptr @__memccpy_chk(ptr @ro, ptr @s, i32 108, i64 6, i64 3)\n  ret i32 0")).1
  == "ub"
-- The stop is read from bytes a live `captures` keeps private: `unsupported` before the abort.
#guard (run (leakVia dCcpyChk
  "call ptr @__memccpy_chk(ptr %hi, ptr %slot, i32 0, i64 16, i64 15)")).1.startsWith
  "unsupported: the address"
#guard (run (leakVia dCcpyChk
  "call ptr @__memccpy_chk(ptr %hi, ptr %slot, i32 0, i64 16, i64 15)" false)).1 == "trap"

/-! ## The base call's own rules within `destlen` -/

-- A source without its NUL in its object (L04), overlap, and the bar on `strlen`'s scan.
#guard (run (prog gNoNul (dChk "__strcpy_chk" "ptr, ptr, i64") s!"{dst8}\n\
  %r = call ptr @__strcpy_chk(ptr %d, ptr @s, i64 8)\n  ret i32 0")).1 == "ub"
#guard (run (prog "" (dChk "__memcpy_chk" "ptr, ptr, i64, i64") s!"{dst8}\n\
  %e = getelementptr i8, ptr %d, i64 2\n\
  %r = call ptr @__memcpy_chk(ptr %d, ptr %e, i64 4, i64 8)\n  ret i32 0")).1 == "ub"
#guard (run (leakVia "declare i64 @__strlen_chk(ptr, i64)"
  "call i64 @__strlen_chk(ptr %slot, i64 16)")).1.startsWith "unsupported: the address"
#guard (run (leakVia "declare i64 @__strlen_chk(ptr, i64)"
  "call i64 @__strlen_chk(ptr %slot, i64 16)" false)).1 == "ret 0"

end LLVM2Lean.Tests.IR.Sem.Fortify
