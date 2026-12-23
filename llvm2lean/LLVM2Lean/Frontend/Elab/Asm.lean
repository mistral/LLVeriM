import LLVM2Lean.Frontend.Raw

/-!
# Recognised inline assembly

The semantics runs no machine code: a call of inline assembly is refused (`Elab.callee`), except
the empty barrier (`Elab.asmBarrier?`). A few templates that a compiler emits verbatim do what a
function the semantics already models does. The table `rows` lists them: each row reads a template
and a constraint string (`Row.read`), and gives the call's result and operand types and the callee
the call becomes (`Shape`), a declaration the front end adds or an intrinsic (`Target`). TinyGo's
`setjmp` rows, one per version of its template, each match one exact template and constraint
string; the `syscall` row reads every spelling of x86-64 Linux's system-call convention that TinyGo
and musl emit (`syscallOf?`). TinyGo's templates are under the BSD 3-Clause License and musl's under
the MIT License; see `THIRD-PARTY.md`.

Before anything else reads the module, `recognise` rewrites each `call` of a listed template into a
direct call of the row's callee, with the call's own attributes and operands, and declares the
callee. The rest of the front end and the semantics then see an ordinary direct call. A template
that no row lists, a listed one called by `invoke` or `callbr`, and a listed one whose flags or
types differ from the row's stay calls of inline assembly and are refused as before.

Each row is a trusted reading of its template: nothing checks that the machine code does what the
callee does. `--assumptions` lists each row a module uses as the assumption `asm-template:<id>`,
with the source of the reading (`templateNotes`).
-/

namespace LLVM2Lean.Frontend.Elab.Asm

open LLVM2Lean.Frontend

/-- **What a recognised call becomes**: a call of a declaration the front end adds, under a name
outside C's namespace (`llvm2lean.asm.`), with its function attributes; or a call of an intrinsic,
declared at the row's type when the module does not declare it. An intrinsic is named by its full
name (`llvm.…`), or, for one without an `llvm.` name (`IR.Intrinsic.syscall`), by the front end's
name for it (`syscallName`), which the module may not declare itself. -/
inductive Target where
  | decl (name : String) (fnAttrs : List Raw.Attr)
  | intrinsic (name : String)
  deriving Repr, BEq, Inhabited

/-- The callee's name. -/
def Target.name : Target → String
  | .decl n _ | .intrinsic n => n

/-- The function attributes of the declaration the front end adds. -/
def Target.fnAttrs : Target → List Raw.Attr
  | .decl _ a => a
  | .intrinsic _ => []

/-- **What a row reads in a call of inline assembly**: the call's result and operand types, and
the callee the call becomes. -/
structure Shape where
  /-- The call's result type. -/
  ret : Raw.Ty
  /-- The call's operand types. -/
  params : List Raw.Ty
  /-- The callee the call becomes. -/
  target : Target
  deriving Repr, BEq, Inhabited

/-- **A row of the table**: the calls of inline assembly it matches, and their callee. -/
structure Row where
  /-- The row's name: `--assumptions` lists a module that uses it under `asm-template:<id>`. -/
  id : String
  /-- The shape of a call of the template (its escapes decoded: `\0A` is a newline) under the
  constraint string, when the row reads them; `none` for any other pair. -/
  read : String → String → Option Shape
  /-- The `sideeffect` flag. The other flags (`alignstack`, `inteldialect`, `unwind`) are off. -/
  sideEffect : Bool
  /-- The function attributes the call must carry, by name: `returns_twice` for a template that
  returns twice, so that LLVM compiled the call as one that does. -/
  callAttrs : List String
  /-- The reading's source, as `--assumptions` states it. -/
  note : String
  deriving Inhabited

/-- A row that reads one exact template and constraint string, at one shape. -/
def Row.exact (template constraints : String) (sh : Shape) :
    String → String → Option Shape :=
  fun t c => if t == template && c == constraints then some sh else none

/-- The shape of TinyGo's `setjmp` (`tinygoSetjmp`): the defer frame in, a word out, and the
declaration `llvm2lean.asm.tinygo_setjmp`, `returns_twice`. -/
def tinygoSetjmpShape : Shape :=
  { ret := .int 64, params := [.ptr 0],
    target := .decl "llvm2lean.asm.tinygo_setjmp" [.enum "returns_twice"] }

/-- **TinyGo's `setjmp`** on x86-64 before v0.45.0 (its template is `tinygoSetjmpRbp`): the
assembly TinyGo emits in a function that defers (`compiler/defer.go`), called with the defer
frame in `rbx` and marked `returns_twice`. It stores the address of its label `1` at offset 8 of the
frame and returns 0 in `rax`; TinyGo's `tinygo_longjmp` loads the stack pointer from offset 0 and
that address from offset 8, and jumps there with the address in `rax`, nonzero, so the call returns
a second time. It becomes a call of
`llvm2lean.asm.tinygo_setjmp`, a `setjmp` primitive whose register area is the 8 bytes at offset 8
(`IR.Sjlj.primOf`). The clobber list ends with `~{memory}`, so LLVM already assumes the call may
read and write memory; the row adds no deviation. -/
def tinygoSetjmp : Row where
  id := "tinygo-setjmp"
  read := Row.exact "\nleaq 1f(%rip), %rax\nmovq %rax, 8(%rbx)\nxorq %rax, %rax\n1:"
    "={rax},{rbx},~{rbx},~{rcx},~{rdx},~{rsi},~{rdi},~{rbp},~{r8},~{r9},~{r10},\
    ~{r11},~{r12},~{r13},~{r14},~{r15},~{xmm0},~{xmm1},~{xmm2},~{xmm3},~{xmm4},~{xmm5},~{xmm6},\
    ~{xmm7},~{xmm8},~{xmm9},~{xmm10},~{xmm11},~{xmm12},~{xmm13},~{xmm14},~{xmm15},~{xmm16},\
    ~{xmm17},~{xmm18},~{xmm19},~{xmm20},~{xmm21},~{xmm22},~{xmm23},~{xmm24},~{xmm25},~{xmm26},\
    ~{xmm27},~{xmm28},~{xmm29},~{xmm30},~{xmm31},~{fpsr},~{fpcr},~{flags},~{dirflag},~{memory}"
    tinygoSetjmpShape
  sideEffect := false
  callAttrs := ["returns_twice"]
  note := "TinyGo's x86-64 setjmp assembly (compiler/defer.go), read as a setjmp whose register \
    area is the 8 bytes at offset 8 of the defer frame, where it stores its resume address; its \
    first return is 0 and its second, through tinygo_longjmp, is nonzero. Not checked against the \
    machine code: a stated assumption"

/-- The shape of the `setjmp` of TinyGo v0.45.0 (`tinygoSetjmpRbp`): that of `tinygoSetjmpShape`,
under the declaration `llvm2lean.asm.tinygo_setjmp_rbp`. -/
def tinygoSetjmpRbpShape : Shape :=
  { tinygoSetjmpShape with
    target := .decl "llvm2lean.asm.tinygo_setjmp_rbp" [.enum "returns_twice"] }

/-- **TinyGo v0.45.0's `setjmp`** on x86-64: the template of `tinygoSetjmp` with `movq %rbp,
16(%rbx)` after the store of the resume address, and no `~{rbp}` clobber (`compiler/defer.go`: `rbp`
is saved in the defer frame and restored by `tinygo_longjmp`, `src/runtime/asm_amd64.S`, not
clobbered). It becomes a call of `llvm2lean.asm.tinygo_setjmp_rbp`, a `setjmp` primitive whose
register area is the 16 bytes at offset 8, the resume address and the frame pointer
(`IR.Sjlj.primOf`); `tinygo_longjmp` reads the same bytes. The frame pointer is register state the
semantics does not hold: the area keeps its bytes, which the jump compares, and nothing reads them
as a register. The clobber list ends with `~{memory}`, as the other row's. -/
def tinygoSetjmpRbp : Row where
  id := "tinygo-setjmp-rbp"
  read := Row.exact
    "\nleaq 1f(%rip), %rax\nmovq %rax, 8(%rbx)\nmovq %rbp, 16(%rbx)\nxorq %rax, %rax\n1:"
    "={rax},{rbx},~{rbx},~{rcx},~{rdx},~{rsi},~{rdi},~{r8},~{r9},~{r10},\
    ~{r11},~{r12},~{r13},~{r14},~{r15},~{xmm0},~{xmm1},~{xmm2},~{xmm3},~{xmm4},~{xmm5},~{xmm6},\
    ~{xmm7},~{xmm8},~{xmm9},~{xmm10},~{xmm11},~{xmm12},~{xmm13},~{xmm14},~{xmm15},~{xmm16},\
    ~{xmm17},~{xmm18},~{xmm19},~{xmm20},~{xmm21},~{xmm22},~{xmm23},~{xmm24},~{xmm25},~{xmm26},\
    ~{xmm27},~{xmm28},~{xmm29},~{xmm30},~{xmm31},~{fpsr},~{fpcr},~{flags},~{dirflag},~{memory}"
    tinygoSetjmpRbpShape
  sideEffect := false
  callAttrs := ["returns_twice"]
  note := "TinyGo v0.45.0's x86-64 setjmp assembly (compiler/defer.go), read as a setjmp whose \
    register area is the 16 bytes at offset 8 of the defer frame, where it stores its resume \
    address and the frame pointer; its first return is 0 and its second, through tinygo_longjmp, \
    is nonzero. Not checked against the machine code: a stated assumption"

/-! ## The `syscall` row -/

/-- `s` without leading and trailing whitespace. -/
def trimWs (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- A constraint with its register written as its 64-bit name: Clang writes the register class
letters `a`, `D`, `S`, `d` and the 32- and 16-bit names (`{eax}`, `{ax}`), and LLVM gives the
64-bit register to an `i64` operand whatever the name. -/
def normReg (k : String) : String :=
  match k with
  | "={ax}" | "={eax}" | "=a" => "={rax}"
  | "{ax}" | "{eax}" | "a" => "{rax}"
  | "{di}" | "{edi}" | "D" => "{rdi}"
  | "{si}" | "{esi}" | "S" => "{rsi}"
  | "{dx}" | "{edx}" | "d" => "{rdx}"
  | "~{cx}" | "~{ecx}" => "~{rcx}"
  | k => k

/-- The argument registers of x86-64 Linux's system calls, in order (`entry_64.S`: `rdi`, `rsi`,
`rdx`, `r10`, `r8`, `r9`). -/
def syscallRegs : List String := ["{rdi}", "{rsi}", "{rdx}", "{r10}", "{r8}", "{r9}"]

/-- The clobbers a `syscall` template may list: `rcx` and `r11`, which the instruction overwrites
(both required), memory, and the flags and floating-point status LLVM's x86 back end adds
(`~{dirflag}`, `~{fpsr}`, `~{flags}`). -/
def syscallClobbers : List String :=
  ["~{rcx}", "~{r11}", "~{memory}", "~{dirflag}", "~{fpsr}", "~{flags}"]

/-- **A `syscall` template's reading**: the number of argument registers `n` and whether the
constraints clobber memory, when the template is `syscall` (whitespace around it aside) and the
constraint string, its registers normalised (`normReg`), is: the result in `rax`; the number in
`rax`, named or tied to the result (`0`); the first `n` argument registers (`syscallRegs`); then
clobbers of `syscallClobbers` only, `~{rcx}` and `~{r11}` among them. TinyGo's templates
(`compiler/syscall.go`: `={rax},0,{rdi},{rsi},{rdx},{r10},{r8},{r9},~{rcx},~{r11}` and its
three-argument form) and musl's (`arch/x86_64/syscall_arch.h`, as Clang writes it:
`={ax},{ax},{di},{si},{dx},~{rcx},~{r11},~{memory},~{dirflag},~{fpsr},~{flags}`) are such. -/
def syscallOf? (template constraints : String) : Option (Nat × Bool) :=
  if trimWs template != "syscall" then none else
  match (constraints.splitOn ",").map (normReg ∘ trimWs) with
  | "={rax}" :: num :: rest =>
    let ins := rest.takeWhile (!·.startsWith "~")
    let clob := rest.dropWhile (!·.startsWith "~")
    if (num == "0" || num == "{rax}") && ins == syscallRegs.take ins.length &&
        clob.all syscallClobbers.contains && clob.contains "~{rcx}" && clob.contains "~{r11}" then
      some (ins.length, clob.contains "~{memory}")
    else none
  | _ => none

/-- **The front end's name for `IR.Intrinsic.syscall n mem`**: `llvm2lean.asm.syscall.<n>`, with
`.mem` when the call clobbers memory. -/
def syscallName (n : Nat) (mem : Bool) : String :=
  s!"llvm2lean.asm.syscall.{n}" ++ if mem then ".mem" else ""

/-- The `syscall` intrinsic a name of `syscallName` denotes, as its arity and memory flag. -/
def syscallNamed? (name : String) : Option (Nat × Bool) :=
  (List.range 7).flatMap (fun n => [(n, false), (n, true)]) |>.find? fun (n, m) =>
    syscallName n m == name

/-- **The shape of `IR.Intrinsic.syscall n mem`**: the number and `n` argument registers, all
`i64`, an `i64` result, and the intrinsic under the front end's name for it. -/
def syscallShape (n : Nat) (mem : Bool) : Shape :=
  { ret := .int 64, params := List.replicate (n + 1) (.int 64),
    target := .intrinsic (syscallName n mem) }

/-- **x86-64 Linux's raw system call**: the `syscall` instruction with the number in `rax` and up
to six arguments in `rdi`, `rsi`, `rdx`, `r10`, `r8`, `r9` (the kernel's `entry_64.S`), every
spelling `syscallOf?` reads, `sideeffect`, all operands and the result `i64`. It becomes the
intrinsic `IR.Intrinsic.syscall n mem` (`Sem/Sys/Raw.lean`), `mem` the `~{memory}` clobber:
without it, a call that reads or writes a buffer is UB (LangRef: the clobber "indicates that the
assembly reads and writes to arbitrary undeclared memory locations"). -/
def syscall : Row where
  id := "syscall"
  read t c := (syscallOf? t c).map fun (n, mem) => syscallShape n mem
  sideEffect := true
  callAttrs := []
  note := "x86-64 Linux's syscall instruction (TinyGo's compiler/syscall.go, musl's \
    arch/x86_64/syscall_arch.h), read as the raw system-call entry: the number in rax, the \
    arguments in rdi, rsi, rdx, r10, r8, r9, the result in rax, memory accessed only with the \
    ~{memory} clobber. Not checked against the machine code: a stated assumption"

/-- **The table.** -/
def rows : List Row := [tinygoSetjmp, tinygoSetjmpRbp, syscall]

/-- The row that reads a callee's template and constraint string, with its reading. -/
def rowOf? (v : Raw.Value) : Option (Row × Shape) :=
  match v with
  | .inlineAsm _ _ _ _ asm cons => rows.findSome? fun r => (r.read asm cons).map (r, ·)
  | _ => none

/-- **The call is the row's**: the row's flags, a result of the shape's type (written alone or as
the function type), operands of the shape's types, no operand bundle, the default calling
convention and address space, and the function attributes the row requires. -/
def Row.fits (r : Row) (sh : Shape) (c : Raw.Call) : Bool :=
  (match c.callee with
    | .inlineAsm se as intel uw _ _ => se == r.sideEffect && !as && !intel && !uw
    | _ => false) &&
  (c.ty == sh.ret || c.ty == .fn sh.ret sh.params false) &&
  c.args.map (·.ty) == sh.params && c.bundles.isEmpty && c.cc.isNone &&
  c.addrSpace.all (· == 0) && !c.varArgDots &&
  r.callAttrs.all fun a => c.fnAttrs.contains (.enum a)

/-- **A `call` of a listed template, rewritten**: a direct call of the row's callee, with the
call's own attributes and operands; `none` for any other call. A call of a listed template that
does not fit the row is refused, naming the row. -/
def rewriteCall (c : Raw.Call) : Except String (Option (Row × Shape × Raw.Call)) := do
  let some (r, sh) := rowOf? c.callee | return none
  unless r.fits sh c do
    throw s!"unsupported call of the inline-assembly template asm-template:{r.id} with other \
      flags, types, operand bundles or attributes than its row's (Frontend/Elab/Asm.lean)"
  return some (r, sh, { c with callee := .global (.named sh.target.name), ty := sh.ret })

/-- A block with its listed templates' `call`s rewritten, and the rows they use. -/
def rewriteBlock (b : Raw.Block) : Except String (Raw.Block × List (Row × Shape)) := do
  let mut used : List (Row × Shape) := []
  let mut insts : List (Raw.Stmt Raw.Inst) := []
  for s in b.insts do
    match s.op with
    | .call k fmf c =>
      match ← rewriteCall c with
      | some (r, sh, c') =>
        used := (r, sh) :: used
        insts := { s with op := .call k fmf c' } :: insts
      | none => insts := s :: insts
    | _ => insts := s :: insts
  return ({ b with insts := insts.reverse }, used.reverse)

/-- The declaration the front end adds for a shape's callee. -/
def Shape.decl (sh : Shape) : Raw.Function :=
  { name := .named sh.target.name, retTy := sh.ret, params := sh.params.map ({ ty := · }),
    fnAttrs := sh.target.fnAttrs }

/-- The module's own symbol of that name, if any: a function, a global variable or an alias. -/
def symbolNamed? (rm : Raw.Module) (n : String) : Option (Option Raw.Function) :=
  match rm.functions.find? (·.name == .named n) with
  | some f => some (some f)
  | none =>
    if rm.globals.any (·.name == .named n) || rm.aliases.any (·.name == .named n) then some none
    else none

/-- The front end's declaration of `IR.Intrinsic.syscall n mem` (`syscallShape`). -/
def syscallDecl (n : Nat) (mem : Bool) : Raw.Function := (syscallShape n mem).decl

/-- **The module with its listed templates' calls rewritten and their callees declared** (the
declarations follow the module's functions, in the order of first use). A declaration's name must be
free: a module with a symbol of that name is refused. An intrinsic may be declared already, at the
row's type: an `llvm.` intrinsic by the module, a `syscall` intrinsic by an earlier rewrite, so
that rewriting twice is rewriting once. Any other symbol under a `syscall` intrinsic's name
(`syscallName`) is refused, whether or not the module uses the row. -/
def recognise (rm : Raw.Module) : Except String Raw.Module := do
  let refuse (s : String) : Except String Unit :=
    throw s!"unsupported symbol @{s}: the front end's name of the intrinsic the inline-assembly \
      template asm-template:{syscall.id} becomes"
  for f in rm.functions do
    if let .named s := f.name then
      if let some (n, mem) := syscallNamed? s then
        unless f == syscallDecl n mem do refuse s
  for n in rm.globals.map (·.name) ++ rm.aliases.map (·.name) do
    if let .named s := n then
      if (syscallNamed? s).isSome then refuse s
  let mut used : List (Row × Shape) := []
  let mut fns : List Raw.Function := []
  for f in rm.functions do
    match f.body with
    | some bs =>
      let mut bs' : List Raw.Block := []
      for b in bs do
        let (b', u) ← rewriteBlock b
        bs' := b' :: bs'
        used := used ++ u.filter fun (_, sh) => !used.any (·.2.target.name == sh.target.name)
      fns := { f with body := some bs'.reverse } :: fns
    | none => fns := f :: fns
  let mut decls : List Raw.Function := []
  for (r, sh) in used do
    match sh.target, symbolNamed? rm sh.target.name with
    | _, none => decls := decls ++ [sh.decl]
    | .intrinsic _, some (some f) =>
      unless f.body.isNone && f.retTy == sh.ret && f.params.map (·.ty) == sh.params &&
          !f.varArgs do
        throw s!"declaration @{sh.target.name}: a type other than the one the inline-assembly \
          template asm-template:{r.id} is called at"
    | _, some _ =>
      throw s!"unsupported symbol @{sh.target.name}: the name of the declaration the front end \
        gives the inline-assembly template asm-template:{r.id}"
  return { rm with functions := fns.reverse ++ decls }

/-- The rows whose template a `call` of the module has (each once, in the table's order). -/
def rowsUsed (rm : Raw.Module) : List Row :=
  rows.filter fun r => rm.functions.any fun f => (f.body.getD []).any fun b =>
    b.insts.any fun s => match s.op with
      | .call _ _ c => (rowOf? c.callee).any (·.1.id == r.id)
      | _ => false

/-- **The `asm-template:<id>` assumptions of a module** (`--assumptions`): one per row it uses,
with the source of the reading. -/
def templateNotes (rm : Raw.Module) : List (String × String) :=
  (rowsUsed rm).map fun r => ("asm-template:" ++ r.id, r.note)

end LLVM2Lean.Frontend.Elab.Asm
