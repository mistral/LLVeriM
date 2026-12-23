import LLVM2Lean.Tests.Frontend.Common
import LLVM2Lean.Frontend.Elab
import LLVM2Lean.Frontend.Elab.Asm
import LLVM2Lean.IR.Sjlj.Prim
import LLVM2Lean.IR.Sem.Exec
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.Tests.IR.Sjlj.Run

/-!
# Tests of `LLVM2Lean.Frontend.Elab.Asm` (recognised inline assembly)

* **TinyGo's `setjmp`** on the twins `corpus/tinygo/tinygo_defer.ll` and `tinygo_stale.ll`: the
  assembly call becomes a direct call of `llvm2lean.asm.tinygo_setjmp`, declared `returns_twice`
  after the module's functions; the module elaborates, declares two jump primitives, and the call
  keeps `returns_twice`, so the jump wrapper's `siteOK` admits it. The declaration's name is the
  one `IR.Sjlj.primOf` reads as TinyGo's `setjmp`.
* **TinyGo v0.45.0's `setjmp`** on the twin `corpus/tinygo/tinygo_defer_rbp.ll`: its template stores
  `rbp` at offset 16 and clobbers no `rbp`; it becomes a call of `llvm2lean.asm.tinygo_setjmp_rbp`,
  a `setjmp` primitive of the 16-byte area at offset 8, and the same `tinygo_longjmp` lands at it,
  as at the 8-byte template's record. The variants that stay refused, the run of both twins, and
  `asm-template:tinygo-setjmp-rbp`.
* **What stays refused**: a template one character off, the template with `sideeffect`, at another
  result type or without `returns_twice`, and a module that already has a symbol of the
  declaration's name.
* **No listed template, no change**: `recognise` is the identity on a module without one, and
  rewriting twice is rewriting once.
* **The assumption**: `templateNotes` lists `asm-template:tinygo-setjmp` for the first twins and
  `asm-template:tinygo-setjmp-rbp` for the v0.45.0 twin only.
* **The `syscall` row** on the twins `corpus/syscall/*.ll`: the spellings `syscallOf?` reads
  (TinyGo's two templates with and without `~{memory}`, musl's as Clang writes it) and those it
  does not; each call becomes a call of `IR.Intrinsic.syscall n mem`, its declaration named
  `llvm2lean.asm.syscall.<n>[.mem]`; the calls that stay refused; `asm-template:syscall`. Then
  each twin run from `main`: `write` without the clobber is UB and with it returns 6, `getpid`
  and `exit_group` are defined without it, and musl's tier-1 calls all pass their checks.
-/

namespace LLVM2Lean.Tests.Frontend.Asm

open LLVM2Lean LLVM2Lean.Frontend LLVM2Lean.Tests.Frontend
open LLVM2Lean.Tests.IR.Sjlj (resJ)

def deferLL : String := include_str "../../../corpus/tinygo/tinygo_defer.ll"
def staleLL : String := include_str "../../../corpus/tinygo/tinygo_stale.ll"

/-- The module with its listed templates rewritten. -/
def recog (s : String) : Except String Raw.Module := Elab.Asm.recognise (parse! s)

/-- The module rewritten, then elaborated: what `Elab.elabModuleFull` does. -/
def elabR (s : String) : Except String IR.Module := do Elab.elabModule (← recog s)

/-- Both succeed with the same module, or both fail with the same error. -/
def same : Except String Raw.Module → Except String Raw.Module → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

/-- The error, or `""`. -/
def errOf {α : Type} : Except String α → String
  | .error e => e
  | .ok _ => ""

/-- The direct calls of declaration `name` in the module's definitions, with whether each call
carries `returns_twice`. -/
def callsOf (m : IR.Module) (name : String) : List Bool :=
  m.funcs.toList.flatMap fun f => f.blocks.toList.flatMap fun b => b.insts.filterMap fun
    | .call c => match c.callee with
      | .external d => if (m.decls[d]?).any (·.name == name) then some c.attrs.returnsTwice
        else none
      | _ => none
    | _ => none

/-- The declaration named `name`, if the module has one. -/
def declNamed? (m : IR.Module) (name : String) : Option IR.Decl :=
  m.decls.find? (·.name == name)

/-! ## TinyGo's `setjmp` -/

#guard Elab.Asm.tinygoSetjmpShape.target.name == IR.Sjlj.tinygoSetjmp
#guard IR.Sjlj.primOf IR.Sjlj.tinygoSetjmp == some (.set 8 false 8)
-- The first return is `i64 0` for TinyGo's `setjmp` (`call i64 asm`), `i32 0` for C's.
#guard (IR.Sjlj.Prim.set 8 false 8).retWidth == 64
#guard (IR.Sjlj.Prim.set 0 true 96).retWidth == 32

-- The rewritten call and the added declaration, last among the module's functions.
#guard match recog deferLL with
  | .ok rm =>
    (rm.functions.getLast?.map (·.name)) == some (.named "llvm2lean.asm.tinygo_setjmp") &&
    (rm.functions.getLast?.any fun f => f.body.isNone &&
      f.fnAttrs == [.enum "returns_twice"] && f.retTy == .int 64 && f.params.map (·.ty) == [.ptr 0])
  | .error _ => false

#guard errOf (elabR deferLL) == ""
-- The elaborator rewrites the module itself (`Elab.elabModuleFull`).
#guard errOf (Frontend.elaborate (parse! deferLL)) == ""
#guard errOf (Frontend.elaborate (parse! staleLL)) == ""
#guard errOf (elabR staleLL) == ""

#guard match elabR deferLL with
  | .ok m =>
    m.usesJumps &&
    (declNamed? m IR.Sjlj.tinygoSetjmp).any (·.attrs.returnsTwice) &&
    (declNamed? m "tinygo_longjmp").isSome &&
    callsOf m IR.Sjlj.tinygoSetjmp == [true] && callsOf m "tinygo_longjmp" == [false]
  | .error _ => false

#guard match elabR staleLL with
  | .ok m => m.usesJumps && callsOf m IR.Sjlj.tinygoSetjmp == [true]
  | .error _ => false

/-! ## TinyGo v0.45.0's `setjmp` -/

def deferRbpLL : String := include_str "../../../corpus/tinygo/tinygo_defer_rbp.ll"

#guard Elab.Asm.tinygoSetjmpRbpShape.target.name == IR.Sjlj.tinygoSetjmpRbp
#guard IR.Sjlj.primOf IR.Sjlj.tinygoSetjmpRbp == some (.set 8 false 16)
#guard (IR.Sjlj.Prim.set 8 false 16).retWidth == 64

-- The rewritten call and the added declaration, last among the module's functions.
#guard match recog deferRbpLL with
  | .ok rm =>
    (rm.functions.getLast?.map (·.name)) == some (.named "llvm2lean.asm.tinygo_setjmp_rbp") &&
    (rm.functions.getLast?.any fun f => f.body.isNone &&
      f.fnAttrs == [.enum "returns_twice"] && f.retTy == .int 64 && f.params.map (·.ty) == [.ptr 0])
  | .error _ => false

#guard errOf (elabR deferRbpLL) == ""
#guard errOf (Frontend.elaborate (parse! deferRbpLL)) == ""

-- The new row's call, not the old row's, is in the module: its own declaration, `returns_twice`,
-- and the same jump `tinygo_longjmp`.
#guard match elabR deferRbpLL with
  | .ok m =>
    m.usesJumps &&
    (declNamed? m IR.Sjlj.tinygoSetjmpRbp).any (·.attrs.returnsTwice) &&
    (declNamed? m IR.Sjlj.tinygoSetjmp).isNone &&
    (declNamed? m "tinygo_longjmp").isSome &&
    callsOf m IR.Sjlj.tinygoSetjmpRbp == [true] && callsOf m "tinygo_longjmp" == [false]
  | .error _ => false

-- The old template is not the new row's, nor the new template the old row's.
#guard match elabR deferLL with
  | .ok m => (declNamed? m IR.Sjlj.tinygoSetjmpRbp).isNone
  | .error _ => false

/-- The new twin with its assembly call's text replaced. -/
def deferRbpWith (old new : String) : String := deferRbpLL.replace old new

-- Without the store of `rbp` and without the clobber, the template is the old row's text less its
-- `rbp` clobber: no row reads it. With the clobber but not the store, the old row's text is the
-- new constraint string's: still no row reads the pair.
#guard errOf (elabR (deferRbpWith "\\0Amovq %rbp, 16(%rbx)" "")) |>.endsWith
  "unsupported call to inline assembly"
#guard errOf (elabR (deferRbpWith "~{rdi},~{r8}" "~{rdi},~{rbp},~{r8}")) |>.endsWith
  "unsupported call to inline assembly"
-- The store at another offset, or of another register.
#guard errOf (elabR (deferRbpWith "movq %rbp, 16(%rbx)" "movq %rbp, 24(%rbx)")) |>.endsWith
  "unsupported call to inline assembly"
#guard errOf (elabR (deferRbpWith "movq %rbp, 16(%rbx)" "movq %rsp, 16(%rbx)")) |>.endsWith
  "unsupported call to inline assembly"
-- Other flags, another result type, or no `returns_twice`: refused, naming the row.
#guard (errOf (recog (deferRbpWith "call i64 asm \"" "call i64 asm sideeffect \""))).startsWith
  "unsupported call of the inline-assembly template asm-template:tinygo-setjmp-rbp"
#guard (errOf (recog (deferRbpWith "attributes #0 = { returns_twice }"
  "attributes #0 = { nounwind }"))).startsWith
  "unsupported call of the inline-assembly template asm-template:tinygo-setjmp-rbp"
-- A module that has a symbol of the declaration's name.
#guard (errOf (recog (deferRbpLL ++ "\ndeclare i64 @llvm2lean.asm.tinygo_setjmp_rbp(ptr)\n"))
  ).startsWith "unsupported symbol @llvm2lean.asm.tinygo_setjmp_rbp"

-- Rewriting twice is rewriting once; the assumption names the new row only.
#guard same (do Elab.Asm.recognise (← recog deferRbpLL)) (recog deferRbpLL)
#guard (Elab.Asm.templateNotes (parse! deferRbpLL)).map (·.1) == ["asm-template:tinygo-setjmp-rbp"]

-- The twins, run: the panic lands at the deferring function whichever template recorded, so the
-- one jump reads the 8-byte area's record and the 16-byte area's alike (`main` returns 0).
#guard (match elabR deferLL with | .ok m => resJ m | .error _ => "elab") == "0"
#guard (match elabR deferRbpLL with | .ok m => resJ m | .error _ => "elab") == "0"

/-! ### A jump reads no more than its `setjmp` wrote

One jump serves both templates: over a buffer of the 8-byte area, whose object is exactly the old
extent (16 bytes, the stack pointer and the area), it reads the same 16 bytes it always has, and the
run is as before; a block of 24 bytes or more has the jump read the 8 bytes more, which only a
record of v0.45.0's 24 bytes compares. -/

/-- The `setjmp` call of a twin, its template and constraints as in the twin, on `%buf`. -/
def asmCall (twin : String) : String :=
  ((twin.splitOn "\n").find? (fun l => (l.splitOn "call i64 asm").length > 1)).getD ""
    |>.replace "%frame" "%buf"

/-- A module of one defer-frame-like buffer of `n` bytes (`i8` array, 8-aligned): the stack pointer
stored at offset 0, the template's `setjmp`, then `tinygo_longjmp` on the buffer, after `pre`
(extra instructions between the two). `main` returns 0 on the second return. -/
def bufLL (twin : String) (n : Nat) (pre : String := "") : String :=
  "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:\
64-S128\"\ntarget triple = \"x86_64-unknown-linux-gnu\"\n\
declare ptr @llvm.stacksave.p0()\ndeclare void @tinygo_longjmp(ptr)\n\
define i32 @main() {\nentry:\n  %buf = alloca [" ++ toString n ++ " x i8], align 8\n\
  %sp = call ptr @llvm.stacksave.p0()\n  store ptr %sp, ptr %buf, align 8\n" ++ asmCall twin ++
  "\n  %z = icmp eq i64 %setjmp, 0\n  br i1 %z, label %first, label %second\n\
first:\n" ++ pre ++ "  call void @tinygo_longjmp(ptr %buf)\n  unreachable\n\
second:\n  ret i32 0\n}\nattributes #0 = { returns_twice }\n"

/-- A store of the word 5 at offset `o` of `%buf` (the oracle at zero chooses zero words). -/
def clobber (o : Nat) : String :=
  "  %w = getelementptr inbounds i8, ptr %buf, i64 " ++ toString o ++
  "\n  store i64 5, ptr %w, align 8\n"

def runBuf (s : String) : String := match elabR s with | .ok m => resJ m | .error e => "elab: " ++ e

-- The first template over a buffer of exactly 16 bytes: no undefined behaviour, the jump lands.
#guard runBuf (bufLL deferLL 16) == "0"
#guard runBuf (bufLL deferLL 24) == "0"
-- v0.45.0's over its exact 24 bytes; its `setjmp` over 16 bytes writes past the object.
#guard runBuf (bufLL deferRbpLL 24) == "0"
#guard runBuf (bufLL deferRbpLL 16) == "ub"
-- Each record's own bytes still decide the landing: a store over the resume address changes both,
-- and over the saved `rbp` the record of v0.45.0's only (the first template does not keep it).
#guard runBuf (bufLL deferLL 16 (clobber 8)) == "ub"
#guard runBuf (bufLL deferRbpLL 24 (clobber 8)) == "ub"
#guard runBuf (bufLL deferRbpLL 24 (clobber 16)) == "ub"
#guard runBuf (bufLL deferLL 24 (clobber 16)) == "0"

/-! ### The jump's extra 8 bytes are judged as its first 16

A jump reads the 8 bytes past its first template's 16 (the frame pointer of v0.45.0's area) through
the same checked read, under the same limits: `memory(...)` of the live activations and of the call,
the block's liveness, the pointer's `inrange` window. A block too short to hold them cannot hold a
record of that area, so it is not asked for them, and a jump over such a buffer is judged as it
always was. -/

/-- `bufLL`, its jump made by a function `thrower` that carries `attrs`, on the buffer it is
passed. -/
def viaLL (twin : String) (n : Nat) (attrs : String) : String :=
  (bufLL twin n).replace "call void @tinygo_longjmp(ptr %buf)" "call void @thrower(ptr %buf)" ++
  "define void @thrower(ptr %b) " ++ attrs ++
  " {\nentry:\n  call void @tinygo_longjmp(ptr %b)\n  unreachable\n}\n"

-- No limit: both templates land. A jump from a function that may not read argument memory is UB
-- for each: the first 16 bytes already are, and so are the 8 more of a 24-byte record.
#guard runBuf (viaLL deferLL 16 "") == "0"
#guard runBuf (viaLL deferRbpLL 24 "") == "0"
#guard runBuf (viaLL deferLL 16 "memory(argmem: none)") == "ub"
#guard runBuf (viaLL deferLL 24 "memory(argmem: none)") == "ub"
#guard runBuf (viaLL deferRbpLL 24 "memory(argmem: none)") == "ub"
-- Reading argument memory is allowed: the same buffers land.
#guard runBuf (viaLL deferLL 16 "memory(argmem: read)") == "0"
#guard runBuf (viaLL deferLL 24 "memory(argmem: read)") == "0"
#guard runBuf (viaLL deferRbpLL 24 "memory(argmem: read)") == "0"

/-- `bufLL` over a global of `n` bytes, the jump's pointer carrying an `inrange(0, w)` window (16:
the first 16 bytes are inside it, the 8 more of a 24-byte record are not). -/
def inrLL (twin : String) (n : Nat) (w : Nat := 16) : String :=
  let g := "([" ++ toString n ++ " x i8], ptr @g, i64 0, i64 0)"
  ((bufLL twin n).replace ("%buf = alloca [" ++ toString n ++ " x i8], align 8")
      ("%buf = getelementptr inbounds [" ++ toString n ++ " x i8], ptr @g, i64 0, i64 0")).replace
      "@tinygo_longjmp(ptr %buf)"
      ("@tinygo_longjmp(ptr getelementptr inbounds inrange(0, " ++ toString w ++ ") " ++ g ++
        ")") ++
  "\n@g = global [" ++ toString n ++ " x i8] zeroinitializer, align 8\n"

#guard runBuf (inrLL deferLL 16) == "0"
#guard runBuf (inrLL deferRbpLL 24) == "ub"
#guard runBuf (inrLL deferRbpLL 24 24) == "0"

/-! ## What stays refused -/

/-- The defer twin with its assembly call's text replaced. -/
def deferWith (old new : String) : String := deferLL.replace old new

-- A template one character off is inline assembly the semantics does not run.
#guard errOf (elabR (deferWith "xorq %rax, %rax" "xorl %eax, %eax")) |>.endsWith
  "unsupported call to inline assembly"
-- So is a constraint string one clobber short.
#guard errOf (elabR (deferWith "~{dirflag},~{memory}" "~{dirflag}")) |>.endsWith
  "unsupported call to inline assembly"
-- The listed template with other flags, at another type or without `returns_twice`: refused,
-- naming the row.
#guard (errOf (recog (deferWith "call i64 asm \"" "call i64 asm sideeffect \""))).startsWith
  "unsupported call of the inline-assembly template asm-template:tinygo-setjmp"
#guard (errOf (recog ((deferWith "%setjmp = call i64 asm" "%setjmp = call i32 asm").replace
  "icmp eq i64 %setjmp" "icmp eq i32 %setjmp"))).startsWith
  "unsupported call of the inline-assembly template asm-template:tinygo-setjmp"
#guard (errOf (recog (deferWith "attributes #0 = { returns_twice }" "attributes #0 = { nounwind }"))
  ).startsWith "unsupported call of the inline-assembly template asm-template:tinygo-setjmp"
-- A module that has a symbol of the declaration's name.
#guard (errOf (recog (deferLL ++ "\ndeclare i64 @llvm2lean.asm.tinygo_setjmp(ptr)\n"))).startsWith
  "unsupported symbol @llvm2lean.asm.tinygo_setjmp"
#guard (errOf (recog (deferLL ++ "\n@llvm2lean.asm.tinygo_setjmp = global i32 0\n"))).startsWith
  "unsupported symbol @llvm2lean.asm.tinygo_setjmp"

/-! ## No listed template, no change -/

def plainLL : String := "
declare void @g(ptr)
define i32 @f(ptr %p) {
  call void @g(ptr %p)
  call void asm sideeffect \"\", \"~{memory}\"()
  ret i32 0
}
"

#guard same (recog plainLL) (.ok (parse! plainLL))
#guard same (do Elab.Asm.recognise (← recog deferLL)) (recog deferLL)
#guard same (do Elab.Asm.recognise (← recog staleLL)) (recog staleLL)

/-! ## The assumption -/

#guard (Elab.Asm.templateNotes (parse! deferLL)).map (·.1) == ["asm-template:tinygo-setjmp"]
#guard (Elab.Asm.templateNotes (parse! staleLL)).map (·.1) == ["asm-template:tinygo-setjmp"]
#guard (Elab.Asm.templateNotes (parse! plainLL)).isEmpty

/-! ## The `syscall` row -/

def writeLL : String := include_str "../../../corpus/syscall/sys_write.ll"
def writeMemLL : String := include_str "../../../corpus/syscall/sys_write_mem.ll"
def getpidLL : String := include_str "../../../corpus/syscall/sys_getpid.ll"
def exitGroupLL : String := include_str "../../../corpus/syscall/sys_exit_group.ll"
def muslLL : String := include_str "../../../corpus/syscall/sys_musl.ll"

/-- TinyGo's constraint strings (`compiler/syscall.go`): six arguments, and three. -/
def tinygo6 : String := "={rax},0,{rdi},{rsi},{rdx},{r10},{r8},{r9},~{rcx},~{r11}"
def tinygo3 : String := "={rax},0,{rdi},{rsi},{rdx},~{rcx},~{r11}"
/-- musl's `__syscall3`, as Clang writes it. -/
def musl3 : String :=
  "={ax},{ax},{di},{si},{dx},~{rcx},~{r11},~{memory},~{dirflag},~{fpsr},~{flags}"

#guard Elab.Asm.syscallOf? "syscall" tinygo6 == some (6, false)
#guard Elab.Asm.syscallOf? "syscall" tinygo3 == some (3, false)
#guard Elab.Asm.syscallOf? "syscall" (tinygo3 ++ ",~{memory}") == some (3, true)
#guard Elab.Asm.syscallOf? "syscall" musl3 == some (3, true)
-- musl's `__syscall6`, as Clang 23.1.6 writes it (`r10`, `r8`, `r9` as register variables).
#guard Elab.Asm.syscallOf? "syscall"
  "={ax},{ax},{di},{si},{dx},{r10},{r8},{r9},~{rcx},~{r11},~{memory},~{dirflag},~{fpsr},~{flags}" ==
  some (6, true)
#guard Elab.Asm.syscallOf? " syscall\n" "=a,a,D,S,d,{r10},{r8},{r9},~{rcx},~{r11}" ==
  some (6, false)
#guard Elab.Asm.syscallOf? "syscall" "={eax},0,~{r11},~{ecx}" == some (0, false)
-- Not the convention: another instruction, the arguments out of order or past six, a clobber
-- missing or one outside the list, an argument after a clobber.
#guard Elab.Asm.syscallOf? "sysenter" tinygo3 == none
#guard Elab.Asm.syscallOf? "syscall" "={rax},0,{rsi},{rdi},~{rcx},~{r11}" == none
#guard Elab.Asm.syscallOf? "syscall" (tinygo6.replace "{r9}," "{r9},{rbx},") == none
#guard Elab.Asm.syscallOf? "syscall" "={rax},0,{rdi},~{rcx}" == none
#guard Elab.Asm.syscallOf? "syscall" (tinygo3 ++ ",~{rbx}") == none
#guard Elab.Asm.syscallOf? "syscall" "={rax},0,~{rcx},~{r11},{rdi}" == none
#guard Elab.Asm.syscallOf? "syscall" "={rdx},0,~{rcx},~{r11}" == none
-- The front end's names, read back.
#guard (List.range 7).all fun n => [false, true].all fun m =>
  Elab.Asm.syscallNamed? (Elab.Asm.syscallName n m) == some (n, m)
#guard Elab.Asm.syscallName 3 true == "llvm2lean.asm.syscall.3.mem"
#guard Elab.Asm.syscallNamed? "llvm2lean.asm.syscall.7" == none

/-- The `syscall` intrinsics the module's calls invoke, in order. -/
def syscallsOf (m : IR.Module) : List (Nat × Bool) :=
  m.funcs.toList.flatMap fun f => f.blocks.toList.flatMap fun b => b.insts.filterMap fun
    | .call { callee := .intrinsic (.syscall n mem), .. } => some (n, mem)
    | _ => none

-- Each call becomes the intrinsic, declared after the module's functions under its name.
#guard match recog writeLL with
  | .ok rm => (rm.functions.getLast?.map (·.name)) == some (.named "llvm2lean.asm.syscall.3")
  | .error _ => false
#guard (elabR writeLL).toOption.map syscallsOf == some [(3, false)]
#guard (elabR writeMemLL).toOption.map syscallsOf == some [(3, true)]
#guard (elabR getpidLL).toOption.map syscallsOf == some [(6, false)]
#guard (elabR exitGroupLL).toOption.map syscallsOf == some [(6, false)]
#guard (elabR muslLL).toOption.map syscallsOf ==
  some [(3, true), (3, true), (2, true), (3, true), (0, true), (0, true), (1, true)]
#guard errOf (Frontend.elaborate (parse! muslLL)) == ""

-- Refused, naming the row: without `sideeffect`, at another type. Refused as a symbol: any
-- symbol under a `syscall` intrinsic's name but the front end's own declaration, which a module
-- already rewritten has: rewriting twice is rewriting once.
#guard (errOf (recog (writeLL.replace "asm sideeffect" "asm"))).startsWith
  "unsupported call of the inline-assembly template asm-template:syscall"
#guard (errOf (recog ((writeLL.replace "i64 1, i64 1," "i32 1, i64 1,")))).startsWith
  "unsupported call of the inline-assembly template asm-template:syscall"
#guard (errOf (recog (plainLL ++ "\ndeclare i32 @llvm2lean.asm.syscall.0(i64)\n"))).startsWith
  "unsupported symbol @llvm2lean.asm.syscall.0"
#guard (errOf (recog (getpidLL ++ "\n@llvm2lean.asm.syscall.6 = global i32 0\n"))).startsWith
  "unsupported symbol @llvm2lean.asm.syscall.6"
#guard (errOf (recog (getpidLL ++ "\ndeclare i64 @llvm2lean.asm.syscall.6(i64, i64, i64, i64, \
  i64, i64)\n"))).startsWith "unsupported symbol @llvm2lean.asm.syscall.6"
#guard same (do Elab.Asm.recognise (← recog writeLL)) (recog writeLL)
#guard same (do Elab.Asm.recognise (← recog muslLL)) (recog muslLL)

#guard (Elab.Asm.templateNotes (parse! writeLL)).map (·.1) == ["asm-template:syscall"]
#guard (Elab.Asm.templateNotes (parse! muslLL)).map (·.1) == ["asm-template:syscall"]

/-! ## The twins, run -/

open FVM LLVM2Lean.IR in
/-- How `main` of `src` ends, run at the zero oracle: its result, or its outcome. -/
def runMain (src : String) (fuel : Nat := 100000) : String :=
  match Frontend.elaborate (parse! src) with
  | .error e => e
  | .ok m =>
    if !(m.wf matches .ok ()) then "ill-formed" else
    match m.funcs.findIdx? (·.name == "main") with
    | none => "no main"
    | some f =>
      match (Exec.run {} m (Exec.callSetup m f []) Orc.zero (fun () _ _ => ()) fuel ()).1
      with
      | .done _ (.ok (.ret (.int _ (.val x))), _) => s!"ret {x.toNat}"
      | .done _ (.error (.ub _), _) => "ub"
      | .done _ (.error (.unsupported w), _) => s!"unsupported: {w}"
      | .done _ (.error (.exit c), _) => s!"exit {c.toNat}"
      | .done _ _ => "other"
      | .outOfFuel .. => "out of fuel"
      | .stuck _ => "stuck"

-- `write` reads its buffer: UB without `~{memory}`, 6 bytes written with it.
#guard runMain writeLL == "ub"
#guard runMain writeMemLL == "ret 6"
-- `getpid` and `exit_group` read no buffer: defined without the clobber.
#guard runMain getpidLL == "ret 0"
#guard runMain exitGroupLL == "exit 7"
-- musl's tier-1 calls pass every check.
#guard runMain muslLL == "exit 0"

end LLVM2Lean.Tests.Frontend.Asm
