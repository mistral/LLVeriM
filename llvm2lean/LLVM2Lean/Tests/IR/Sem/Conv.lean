import LLVM2Lean.Tests.IR.Sem.Libc
import LLVM2Lean.Tests.IR.Sem.Errno
import LLVM2Lean.Tests.IR.Sem.StrRead

/-!
# Tests of the conversions (`LLVM2Lean/IR/Sem/Libc/Conv.lean`)

Whole programs, linked by the start link so that `errno` exists, run at the oracle whose
environment answers are given, then zero (`Errno.runProg`'s driver). Each prints the result, the
end's offset in the string and `errno`, which the program sets to 777 before the call. The guards
pin the C library's readings L05-L12, L15 and L22 (`corpus/llvm-readings`; RD's inventory rows 16
and 27),
with the values glibc 2.35 printed (`p01-libc`, `p03-underflow`) where the reading leaves no
choice, and both sides of each environment choice where it does.
-/

namespace LLVM2Lean.Tests.IR.Sem.Conv

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-- A string as the body of an LLVM `c"…"` constant: printable characters as they are, the others
and `"` and `\` escaped. -/
def llStr (s : String) : String :=
  String.join (s.toList.map fun c =>
    if ' ' ≤ c && c ≤ '~' && c != '"' && c != '\\' then c.toString
    else
      let h := Nat.toDigits 16 c.toNat
      "\\" ++ String.ofList ((if h.length < 2 then ['0'] else []) ++ h.map Char.toUpper))

/-- Link `src`, run its start function at the environment answers `env` (then zero), and give
standard output, or the outcome when the run is UB or `unsupported`. -/
def runOut (src : String) (env : List Nat := []) : String :=
  match Errno.modOf src with
  | .error e => e
  | .ok m =>
    match Start.link m with
    | .error e => s!"refused: {e}"
    | .ok lm =>
      let h := (Exec.run {} lm (Exec.callSetup lm (Start.startFn lm) []) (Orc.ofList [] env)
        (fun () _ _ => ()) 100000 ()).1
      match h with
      | .done _ (.error (.ub _), _) => "ub"
      | .done _ (.error (.unsupported w), _) => s!"unsupported: {w}"
      | _ => String.ofList ((Exec.stdout (Tests.IR.Sem.Libc.evsOf h)).toList.map
          fun b => Char.ofNat b.toNat)

/-- The program that calls `call` on `@s`, the string `str`, with `%ep` the `endptr`, after
storing 777 into `errno`, and prints the result `%r` as `rf` (after `conv`, which defines
`%x`, `%y` from it), the end's offset and `errno`. -/
def prog (decl str call : String) (conv : String := "") (rf : String := "%ld") : String :=
  let fmt := s!"{rf} %ld %d\n"
  s!"@s = private constant [{str.length + 1} x i8] c\"{llStr str}\\00\"
@fmt = private constant [{fmt.length + 1} x i8] c\"{llStr fmt}\\00\"
{decl}
declare ptr @__errno_location()
declare i32 @printf(ptr, ...)
define i32 @main() \{
  %ep = alloca ptr
  store ptr null, ptr %ep
  %e = call ptr @__errno_location()
  store i32 777, ptr %e
  %r = {call}
{conv}  %end = load ptr, ptr %ep
  %a = ptrtoint ptr %end to i64
  %b = ptrtoint ptr @s to i64
  %d = sub i64 %a, %b
  %v = load i32, ptr %e
  %c = call i32 (ptr, ...) @printf(ptr @fmt, i64 %x, i64 %d, i32 %v)
  ret i32 0
}"

/-- `f` of the `strtol` family on `str` in base `base`: "result end errno". -/
def strtol (f str : String) (base : Int) (env : List Nat := []) (rf := "%ld") : String :=
  let internal := f.endsWith "_internal"
  let decl := if internal then s!"declare i64 @{f}(ptr, ptr, i32, i32)"
    else s!"declare i64 @{f}(ptr, ptr, i32)"
  let extra := if internal then ", i32 0" else ""
  runOut (prog decl str s!"call i64 @{f}(ptr @s, ptr %ep, i32 {base}{extra})"
    "  %x = add i64 %r, 0\n" rf) env

/-- `f` of the `strtod` family on `str`: "bits end errno", the bits in hexadecimal; for
`strtold`, the low 64 bits and the high 16 bits. -/
def strtod (f str : String) (env : List Nat := []) : String :=
  let (ty, conv, rf) := match f with
    | "strtof" => ("float", "  %y = bitcast float %r to i32\n  %x = zext i32 %y to i64\n", "%lx")
    | "strtold" => ("x86_fp80", "  %y = bitcast x86_fp80 %r to i80\n  %x = trunc i80 %y to i64\n  \
        %h1 = lshr i80 %y, 64\n  %h = trunc i80 %h1 to i64\n", "%lx %lx")
    | _ => ("double", "  %x = bitcast double %r to i64\n", "%lx")
  let src := prog s!"declare {ty} @{f}(ptr, ptr)" str s!"call {ty} @{f}(ptr @s, ptr %ep)" conv rf
  let src := if f == "strtold" then src.replace "i64 %x, i64 %d" "i64 %x, i64 %h, i64 %d" else src
  runOut src env

/-- `f` of the `ato*` family on `str`: the result (`atof`'s bits in hexadecimal), or the
outcome. -/
def ato (f str : String) : String :=
  let (ty, conv) := match f with
    | "atoi" => ("i32", "sext i32 %r to i64")
    | "atof" => ("double", "bitcast double %r to i64")
    | _ => ("i64", "add i64 %r, 0")
  let rf := if f == "atof" then "%lx" else "%ld"
  let src := s!"@s = private constant [{str.length + 1} x i8] c\"{llStr str}\\00\"
@fmt = private constant [5 x i8] c\"{rf}\\0A\\00\"
declare {ty} @{f}(ptr)
declare i32 @printf(ptr, ...)
define i32 @main() \{
  %r = call {ty} @{f}(ptr @s)
  %x = {conv}
  %c = call i32 (ptr, ...) @printf(ptr @fmt, i64 %x)
  ret i32 0
}"
  runOut src

/-! ## The subject (C17 7.22.1.4p3-p4, 7.22.1.3p3) -/

#guard strtol "strtol" "42" 10 == "42 2 777\n"
-- White space, a sign, the longest run of the base's digits; base 0 reads the prefixes.
#guard strtol "strtol" "\t\n 077" 0 == "63 6 777\n"
#guard strtol "strtol" "0X1fG" 0 == "31 4 777\n"
#guard strtol "strtoll" "zz" 36 == "1295 2 777\n"
#guard strtod "strtod" "  -1.5e+3xyz" == "c097700000000000 9 777\n"
-- An exponent without digits is not part of the subject; nor is a lone `.`.
#guard strtod "strtod" "1e+" == "3ff0000000000000 1 777\n"
#guard strtod "strtod" ".5" == "3fe0000000000000 2 777\n"
#guard strtod "strtod" "0x1p" == "3ff0000000000000 3 777\n"
#guard strtod "strtod" "0x1.8p1" == "4008000000000000 7 777\n"
-- L06: `0x` before no hexadecimal digit is the subject `0`, the end after the `0`.
#guard strtol "strtol" "0x" 16 == "0 1 777\n"
#guard strtol "strtol" "0x" 0 == "0 1 777\n"
#guard strtol "strtol" " -0xg" 16 == "0 3 777\n"
-- L15: `strtod` of `0x` and `0x.p1` ends after the `0`.
#guard strtod "strtod" "0x" == "0 1 777\n"
#guard strtod "strtod" "0x.p1" == "0 1 777\n"

/-! ## L05: a base outside 0 and 2..36 is UB -/

#guard [1, 37, -1].all fun b => strtol "strtol" "12" b == "ub"
#guard strtol "strtoul" "12" 1 == "ub"

/-! ## L07: `errno` unchanged on success; on an empty subject `EINVAL` or unchanged -/

#guard strtol "strtol" "" 10 == "0 0 777\n"
#guard strtol "strtol" "" 10 [1] == "0 0 22\n"
#guard strtol "strtol" "  +" 10 [1] == "0 0 22\n"
#guard strtod "strtod" "." == "0 0 777\n"
#guard strtod "strtod" "." [1] == "0 0 22\n"

/-! ## L08 and L22: out of range -/

#guard strtol "strtoul" "-1" 10 (rf := "%lu") == "18446744073709551615 2 777\n"
#guard strtol "strtoul" "-18446744073709551615" 10 (rf := "%lu") == "1 21 777\n"
#guard strtol "strtoul" "-18446744073709551616" 10 (rf := "%lu") == "18446744073709551615 21 34\n"
#guard strtol "strtol" "9223372036854775808" 10 == "9223372036854775807 19 34\n"
#guard strtol "strtol" "-9223372036854775809" 10 == "-9223372036854775808 20 34\n"
#guard strtol "strtol" "-9223372036854775808" 10 == "-9223372036854775808 20 777\n"

/-! ## L09: `atoi`'s family is UB where the value does not fit -/

#guard ato "atoi" "99999999999999999999" == "ub"
#guard ato "atoi" "4294967297" == "ub"
#guard ato "atoi" "2147483648" == "ub"
#guard ato "atoi" "2147483647" == "2147483647\n"
#guard ato "atoi" " -2147483648x" == "-2147483648\n"
#guard ato "atoi" "abc" == "0\n"
#guard ato "atol" "9223372036854775807" == "9223372036854775807\n"
#guard ato "atoll" "-9223372036854775809" == "ub"
#guard ato "atof" "1.5" == "3ff8000000000000\n"
#guard ato "atof" "1e999" == "ub"
#guard ato "atof" "1e-400" == "ub"
#guard ato "atof" "-inf" == "fff0000000000000\n"

/-! ## L10: `ERANGE` on underflow

glibc 2.35 sets 34 for `1e-320`, `0x1.8p-1074`, `1e-400` and `2.2250738585072012e-308`, and not for
`0x1p-1074`, `2.2250738585072013e-308` and `0x1.00000000000008p-1050`. Each value is reachable:
an exact result never sets it, a zero from a nonzero value always does, and an inexact one below
`DBL_MIN` sets it at the zero oracle and not at answer 1. -/

#guard strtod "strtod" "1e-320" == "7e8 6 34\n"
#guard strtod "strtod" "1e-320" [1] == "7e8 6 777\n"
#guard strtod "strtod" "0x1.8p-1074" == "2 11 34\n"
#guard strtod "strtod" "1e-400" == "0 6 34\n"
#guard strtod "strtod" "1e-400" [1] == "0 6 34\n"
#guard strtod "strtod" "2.2250738585072012e-308" == "10000000000000 23 34\n"
#guard strtod "strtod" "0x1p-1074" == "1 9 777\n"
#guard strtod "strtod" "2.2250738585072013e-308" [1] == "10000000000000 23 777\n"
#guard strtod "strtod" "0x1.00000000000008p-1050" [1] == "1000000 24 777\n"
-- Overflow: an infinity and `ERANGE`, whatever the exponent's size.
#guard strtod "strtod" "1e999999999" == "7ff0000000000000 11 34\n"
#guard strtod "strtold" "1e5000" == "8000000000000000 7fff 6 34\n"

/-! ## L11: NaNs and infinities -/

#guard strtod "strtod" "nan" == "7ff8000000000000 3 777\n"
-- The sign and payload are the environment's: glibc's `-nan` and `nan(123)` are reachable.
#guard strtod "strtod" "-nan" [1] == "fff8000000000000 4 777\n"
#guard strtod "strtod" "nan(123)" [0x7b * 2] == "7ff800000000007b 8 777\n"
#guard strtod "strtod" "nan(12" == "7ff8000000000000 3 777\n"
#guard strtod "strtod" "infinit" == "7ff0000000000000 3 777\n"
#guard strtod "strtod" "-INFINITY" == "fff0000000000000 9 777\n"

/-! ## L12: `0b` under the `__isoc23_` names only -/

#guard strtol "strtol" "0b101" 0 == "0 1 777\n"
#guard strtol "strtol" "0b101" 2 == "0 1 777\n"
#guard strtol "__isoc23_strtol" "0b101" 0 == "5 5 777\n"
#guard strtol "__isoc23_strtoul" "0B101" 2 (rf := "%lu") == "5 5 777\n"
#guard strtol "__isoc23_strtol" "0b2" 0 == "0 1 777\n"
#guard strtol "__strtol_internal" "-12" 10 == "-12 3 777\n"

/-! ## The formats -/

#guard strtod "strtof" "0.1" == "3dcccccd 3 777\n"
-- `strtold` rounds in x87's format, with its explicit integer bit (as the front end's `0.1`).
#guard strtod "strtold" "0.1" == "cccccccccccccccd 3ffb 3 777\n"

/-! ## The string, `*endptr` and `group` -/

/-- `strtol` on a string of `n` bytes `body` with no NUL, as `@s`, the end through `ep`. -/
def rawStrtol (body : String) (n : Nat) (ep : String) (pre : String := "") : String :=
  s!"@s = private constant [{n} x i8] c\"{body}\"
declare i64 @strtol(ptr, ptr, i32)
define i32 @main() \{
  %ep = alloca ptr
{pre}  %r = call i64 @strtol(ptr @s, ptr {ep}, i32 10)
  %t = trunc i64 %r to i32
  ret i32 %t
}"

-- The string must end within its object (L04's strict reading), though the subject ends before.
#guard (Tests.IR.Sem.Libc.run (rawStrtol "12x" 3 "null")).1 == "ub"
#guard (Tests.IR.Sem.Libc.run (rawStrtol "12\\00" 3 "null")).1 == "ret 12"
-- A null `endptr` stores nothing; an `endptr` into a constant is UB.
#guard (Tests.IR.Sem.Libc.run (rawStrtol "12\\00" 3 "@s")).1 == "ub"
#guard (Tests.IR.Sem.Libc.run (rawStrtol "12\\00" 3 "%ep")).1 == "ret 12"
-- `*endptr` overlapping the string is UB (`restrict`).
#guard (Tests.IR.Sem.Libc.run ((rawStrtol "12\\00" 3 "%ep"
  "  call void @llvm.memcpy.p0.p0.i64(ptr %ep, ptr @s, i64 3, i1 false)\n").replace
  "call i64 @strtol(ptr @s" "call i64 @strtol(ptr %ep" ++
  "\ndeclare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)")).1 == "ub"
-- A nonzero `group` (glibc's locale grouping) is `unsupported`.
#guard (Tests.IR.Sem.Libc.run "@s = private constant [3 x i8] c\"12\\00\"
declare i64 @__strtol_internal(ptr, ptr, i32, i32)
define i32 @main() {
  %r = call i64 @__strtol_internal(ptr @s, ptr null, i32 10, i32 1)
  ret i32 0
}").1.startsWith "unsupported"

/-! ## The `captures` bar on the string's bytes (as `Tests/IR/Sem/StrRead.lean`'s) -/

#guard (Tests.IR.Sem.Libc.run (Tests.IR.Sem.StrRead.leakVia "declare i32 @atoi(ptr)"
  "call i32 @atoi(ptr %slot)")).1.startsWith "unsupported: the address"
#guard (Tests.IR.Sem.Libc.run (Tests.IR.Sem.StrRead.leakVia "declare i64 @strtol(ptr, ptr, i32)"
  "call i64 @strtol(ptr %slot, ptr null, i32 10)")).1.startsWith "unsupported: the address"
#guard (Tests.IR.Sem.Libc.run (Tests.IR.Sem.StrRead.leakVia "declare double @strtod(ptr, ptr)"
  "call double @strtod(ptr %slot, ptr null)" false)).1 == "ret 0"

/-! ## Names, prototypes and attribute rows -/

#guard ["atoi", "atol", "atoll", "atof", "strtol", "strtoll", "strtoul", "strtoull",
  "__isoc23_strtol", "__isoc23_strtoll", "__isoc23_strtoul", "__isoc23_strtoull",
  "__strtol_internal", "__strtoll_internal", "__strtoul_internal", "__strtoull_internal",
  "strtof", "strtod", "strtold"].all fun n =>
    (Libc.Fn.ofName? n).any fun f => f matches .conv _ && (match f with
      | .conv op => op.cName == n
      | _ => false)
#guard (Decl.builtin? { name := "strtol", ty := ⟨[.ptr, .ptr, .int 32], .int 64, false⟩ }) ==
  some (.conv (.strtol false false .c17))
#guard (Decl.builtin? { name := "strtol", ty := ⟨[.ptr, .ptr, .int 64], .int 64, false⟩ }) == none
#guard (Decl.builtin? { name := "strtold", ty := ⟨[.ptr, .ptr], .fp .x86_fp80, false⟩ }) ==
  some (.conv (.strtod .x86_fp80))
-- The string is read and, through `*endptr`, captured; `endptr` is written.
#guard (Libc.Fn.argEffect (.conv (.strtol false false .c17)) 0).returned
#guard (Libc.Fn.argEffect (.conv (.strtod .double)) 1).writes
#guard !(Libc.Fn.argEffect (.conv .atoi) 0).returned && (Libc.Fn.argEffect (.conv .atoi) 0).reads
#guard Libc.Fn.effects (.conv .atof) == Libc.Fn.effects .strlen
-- `*endptr` is judged where it is written: under `memory(argmem: read)` a null `endptr` is
-- defined, another one UB.
#guard (Tests.IR.Sem.Libc.run (rawStrtol "12\\00" 3 "null" |>.replace
  "@strtol(ptr @s, ptr null, i32 10)" "@strtol(ptr @s, ptr null, i32 10) memory(argmem: read)")).1 ==
  "ret 12"
#guard (Tests.IR.Sem.Libc.run (rawStrtol "12\\00" 3 "%ep" |>.replace
  "@strtol(ptr @s, ptr %ep, i32 10)" "@strtol(ptr @s, ptr %ep, i32 10) memory(argmem: read)")).1 ==
  "ub"
#guard Libc.Fn.usesErrno (.conv (.strtod .float)) && !Libc.Fn.usesErrno (.conv .atoi)
#guard !(Libc.Fn.maySync (.conv .atoi)) && !(Libc.Fn.endsRun (.conv .atoi))
#guard Tests.IR.Sem.Libc.ubHas (rawStrtol "12\\00" 3 "%ep" |>.replace
  "declare i64 @strtol(ptr, ptr, i32)" "declare i64 @strtol(ptr captures(none), ptr, i32)")
  "captures"

/-! ## The scanners on their own -/

#guard Libc.scanInt false 0 "  -0x1A".toUTF8.toList == some (true, 26, 7)
#guard Libc.scanInt true 0 "0b".toUTF8.toList == some (false, 0, 1)
#guard Libc.scanInt false 10 " +".toUTF8.toList == none
#guard FpLit.scanFloat "-0x.8p-1q".toList == some (true, .num 8 32, 8)
#guard FpLit.scanFloat "infinity!".toList == some (false, .inf, 8)
#guard FpLit.scanFloat "nan()".toList == some (false, .nan, 5)
#guard FpLit.scanFloat "+e5".toList == none
-- A huge exponent costs no huge power: clamped to one that rounds the same way.
#guard FpLit.scanFloat "1e-99999999999".toList == some (false, .num 1 (10 ^ 5101), 14)

end LLVM2Lean.Tests.IR.Sem.Conv
