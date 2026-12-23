import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Sem.Exec

/-!
# Tests of the ctype built-ins and tables (`LLVM2Lean/IR/Sem/Libc/Ctype.lean`)

The tables against glibc 2.35's C-locale tables, entry by entry; the link objects the start link
adds (`Start.link`); glibc's inline class tests, which read the tables through `__ctype_b_loc`,
at the edges of the domain, by default and under the target fact `ctype-signed-char` (ledger row
L13); the out-of-line functions on the same edges; and writes through a cell or into a table.
-/

namespace LLVM2Lean.Tests.IR.Sem.Ctype

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Libc LLVM2Lean.Frontend

/-! ## The tables against glibc's -/

/-- glibc 2.35's `_nl_C_LC_CTYPE_class` (`locale/C-ctype.c:33-98`), entry by entry from index
`-128`, each two bytes read little-endian. -/
def glibcClass : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 8195, 8194, 8194, 8194, 8194, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  24577, 49156, 49156, 49156, 49156, 49156, 49156, 49156, 49156, 49156, 49156, 49156, 49156, 49156, 49156, 49156,
  55304, 55304, 55304, 55304, 55304, 55304, 55304, 55304, 55304, 55304, 49156, 49156, 49156, 49156, 49156, 49156,
  49156, 54536, 54536, 54536, 54536, 54536, 54536, 50440, 50440, 50440, 50440, 50440, 50440, 50440, 50440, 50440,
  50440, 50440, 50440, 50440, 50440, 50440, 50440, 50440, 50440, 50440, 50440, 49156, 49156, 49156, 49156, 49156,
  49156, 54792, 54792, 54792, 54792, 54792, 54792, 50696, 50696, 50696, 50696, 50696, 50696, 50696, 50696, 50696,
  50696, 50696, 50696, 50696, 50696, 50696, 50696, 50696, 50696, 50696, 50696, 49156, 49156, 49156, 49156, 2,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- glibc 2.35's `_nl_C_LC_CTYPE_toupper` (`locale/C-ctype.c:187-237`) from index `-128`; EOF's
entry is `0xffffffff`. -/
def glibcToupper : List Nat := [
  128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143,
  144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159,
  160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175,
  176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191,
  192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207,
  208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223,
  224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239,
  240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 4294967295,
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
  32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
  48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63,
  64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
  80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
  96, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
  80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 123, 124, 125, 126, 127,
  128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143,
  144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159,
  160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175,
  176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191,
  192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207,
  208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223,
  224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239,
  240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]

/-- glibc 2.35's `_nl_C_LC_CTYPE_tolower` (`locale/C-ctype.c:238-288`) from index `-128`; EOF's
entry is `0xffffffff`. -/
def glibcTolower : List Nat := [
  128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143,
  144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159,
  160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175,
  176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191,
  192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207,
  208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223,
  224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239,
  240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 4294967295,
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
  32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
  48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63,
  64, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111,
  112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 91, 92, 93, 94, 95,
  96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111,
  112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127,
  128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143,
  144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159,
  160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175,
  176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191,
  192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207,
  208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223,
  224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239,
  240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]

/-- Table `t`'s entries over glibc's extent `[-128, 255]`, as the unsigned 32-bit values glibc's
case maps hold (EOF's `-1` is `0xffffffff`). -/
def entries (t : CtypeTab) : List Nat :=
  (List.range 384).map fun k => ((t.entry ((k : Int) - 128)) % 2 ^ 32).toNat

#guard entries .cls == glibcClass
#guard entries .upper == glibcToupper
#guard entries .lower == glibcTolower

-- glibc's class bits, as the probes print them (`p01`, `p04`: `isalpha` 1024, `isupper` 256,
-- `isspace` 8192).
#guard (CClass.alpha.bit, CClass.upper.bit, CClass.space.bit) == (1024, 256, 8192)

-- The default extent is `[-1, 255]`, 257 entries; the fact's `[-128, 255]`, 384.
#guard (ctypeSize false, ctypeSize true) == (257, 384)

/-! ## Runs -/

/-- The module of `src`, checked. -/
def modOf (src : String) : Except String Module := do
  let .ok m := elaborateText src | throw "rejected"
  let .ok () := m.wf | throw "ill-formed"
  return m

/-- How a halted run ended: its result, or its outcome. -/
def verdict : Exec.Halt Event MCfg MEnd → String
  | .done _ (.ok (.ret (.int _ (.val x))), _) => s!"ret {x.toInt}"
  | .done _ (.error (.ub _), _) => "ub"
  | .done _ (.error (.unsupported w), _) => s!"unsupported: {w}"
  | .done _ _ => "other"
  | .outOfFuel .. => "out of fuel"
  | .stuck _ => "stuck"

/-- The linked module of `src` under the fact `sc`, if the link accepts it. -/
def linked (src : String) (sc : Bool := false) : Option Module :=
  (modOf src).toOption.bind fun m => (Start.link m sc).toOption

/-- Run the program `src`, linked, at the zero oracle, under the fact `sc`. -/
def runProg (src : String) (sc : Bool := false) (fuel : Nat := 100000) : String :=
  match modOf src with
  | .error e => e
  | .ok m =>
    match Start.link m sc with
    | .error e => s!"refused: {e}"
    | .ok lm =>
      verdict (Exec.run { ctypeSignedChar := sc } lm (Exec.callSetup lm (Start.startFn lm) [])
        Orc.zero (fun () _ _ => ()) fuel ()).1

/-- Run `main` of `src` itself, unlinked, at the zero oracle. -/
def runMain (src : String) (fuel : Nat := 100000) : String :=
  match modOf src with
  | .error e => e
  | .ok m =>
    match m.funcs.findIdx? (·.name == "main") with
    | none => "no main"
    | some f => verdict (Exec.run {} m (Exec.callSetup m f []) Orc.zero (fun () _ _ => ()) fuel ()).1

/-- glibc's inline `isalpha(c)` (`ctype/ctype.h:89`, `__isctype`) at the index `i`: the class
entry through `__ctype_b_loc`'s cell, masked with `_ISalpha`. -/
def inlineSrc (i : Int) : String := "
declare ptr @__ctype_b_loc() #0
define i32 @main() {
  %p = call ptr @__ctype_b_loc()
  %t = load ptr, ptr %p
  %e = getelementptr inbounds i16, ptr %t, i64 " ++ toString i ++ "
  %v = load i16, ptr %e
  %m = and i16 %v, 1024
  %r = zext i16 %m to i32
  ret i32 %r
}
attributes #0 = { nounwind willreturn memory(none) }
"

-- In the domain: `A` is alphabetic (glibc's 1024), EOF and 255 are in no class.
#guard runProg (inlineSrc 65) == "ret 1024"
#guard runProg (inlineSrc (-1)) == "ret 0"
#guard runProg (inlineSrc 255) == "ret 0"
-- L13: `-2` is outside the default table, UB; under the fact it reads glibc's entry, 0.
#guard runProg (inlineSrc (-2)) == "ub"
#guard runProg (inlineSrc (-2)) (sc := true) == "ret 0"
#guard runProg (inlineSrc (-128)) (sc := true) == "ret 0"
-- `-129` and `256` are outside both extents.
#guard runProg (inlineSrc (-129)) (sc := true) == "ub"
#guard runProg (inlineSrc 256) == "ub"
#guard runProg (inlineSrc 256) (sc := true) == "ub"

-- The link adds the class table and its cell, and only those.
#guard ((linked (inlineSrc 0)).map fun lm => lm.globals.toList.map (·.name)) ==
  some ["__llvm2lean.ctype_b", "__llvm2lean.ctype_b.cell"]

-- Unlinked, the call has no cell to return: `unsupported`, not a value.
#guard (runMain (inlineSrc 65)).startsWith "unsupported"

/-- A call of the out-of-line `f : i32 (i32)` on `c`, its result returned. -/
def callSrc (f : String) (c : Int) : String := "
declare i32 @" ++ f ++ "(i32)
define i32 @main() {
  %r = call i32 @" ++ f ++ "(i32 " ++ toString c ++ ")
  ret i32 %r
}
"

-- A class that holds gives a nonzero `int`, `1` at the zero oracle; one that fails, 0.
#guard runProg (callSrc "isalpha" 65) == "ret 1"
#guard runProg (callSrc "isalpha" 200) == "ret 0"
#guard runProg (callSrc "isdigit" 48) == "ret 1"
#guard runProg (callSrc "isspace" 11) == "ret 1"
#guard runProg (callSrc "isprint" 127) == "ret 0"
#guard runProg (callSrc "isblank" 9) == "ret 1"
-- L13: `isalpha(-2)` is UB, defined under the fact; `-129` is UB under both.
#guard runProg (callSrc "isalpha" (-2)) == "ub"
#guard runProg (callSrc "isalpha" (-2)) (sc := true) == "ret 0"
#guard runProg (callSrc "isalpha" (-129)) (sc := true) == "ub"
#guard runProg (callSrc "isalpha" 256) == "ub"
-- The case maps (L16: 128..255 unchanged), EOF to EOF, and glibc's `i + 256` under the fact.
#guard runProg (callSrc "toupper" 97) == "ret 65"
#guard runProg (callSrc "tolower" 65) == "ret 97"
#guard runProg (callSrc "toupper" 200) == "ret 200"
#guard runProg (callSrc "toupper" (-1)) == "ret -1"
#guard runProg (callSrc "toupper" (-2)) == "ub"
#guard runProg (callSrc "toupper" (-2)) (sc := true) == "ret 254"
#guard runProg (callSrc "tolower" (-128)) (sc := true) == "ret 128"
#guard runProg (callSrc "toupper" 1000) (sc := true) == "ub"
-- `isascii` and `toascii` are defined on every `int`.
#guard runProg (callSrc "isascii" 1000) == "ret 0"
#guard runProg (callSrc "isascii" 65) == "ret 1"
#guard runProg (callSrc "toascii" 200) == "ret 72"
#guard runProg (callSrc "toascii" (-1)) == "ret 127"
-- Out-of-line calls only: the link adds no table.
#guard ((linked (callSrc "isalpha" 65)).map (·.globals.size)) == some 0

/-- A write through `__ctype_b_loc`'s cell (`which` = `cell`) or into the class table. -/
def writeSrc (cell : Bool) : String := "
declare ptr @__ctype_b_loc()
define i32 @main() {
  %p = call ptr @__ctype_b_loc()
  %t = load ptr, ptr %p
" ++ (if cell then "  store ptr null, ptr %p\n" else "  store i16 0, ptr %t\n") ++ "  ret i32 0
}
"

-- Both are `const` objects: a write is UB.
#guard runProg (writeSrc true) == "ub"
#guard runProg (writeSrc false) == "ub"

/-- The cell points to the table's entry `0`: one entry in by default, 128 under the fact. -/
def offsetSrc : String := "
@__ctype_b = external global ptr
declare ptr @__ctype_tolower_loc()
define i32 @main() {
  %p = call ptr @__ctype_tolower_loc()
  %t = load ptr, ptr %p
  %e = getelementptr inbounds i32, ptr %t, i64 65
  %v = load i32, ptr %e
  ret i32 %v
}
"

-- glibc's old data symbol `__ctype_b` is not modelled: the link refuses the module.
#guard (runProg offsetSrc).startsWith "refused"

end LLVM2Lean.Tests.IR.Sem.Ctype
