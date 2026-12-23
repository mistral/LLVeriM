import LLVM2Lean.IR.Sem.Libc.Base

/-!
# `<stdlib.h>`'s built-ins: allocation and the ends of the program

(docs: library functions, "Heap blocks and allocator families"; library functions, "Built-in C
library functions")

`Libc.execAlloc` runs the heap functions (`malloc`, `calloc`, `realloc`, `free`, and C++'s
`operator new`/`delete` with their array and sized forms); `Libc.execEnd` the functions that end
the program (`exit`, `abort`, `std::terminate`, and `__assert_fail`, `assert`'s entry point).
`Libc.exec` (`IR/Sem/Libc.lean`) dispatches to them; their rules are listed in that file's module
documentation.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H] [Who]

namespace Libc

/-- `malloc`-family allocation of `size` bytes, or null on failure. -/
def heapAlloc (cfg : SemCfg) (fam : Fam) (size : Nat) : MG H Val := do
  let ok ← allocOk cfg size
  let c ← chooseInt
  return .ptr (.val (← LHeap.access ‹Who› (.malloc fam size 16 ok c)))

/-- `operator new`/`new[]`: a fresh block; failure would unwind with `std::bad_alloc`. -/
def newAlloc (cfg : SemCfg) (fam : Fam) (size : Nat) : MG H Val := do
  unless ← allocOk cfg size do unsupported "operator new failure (std::bad_alloc unwinding)"
  if Mem.maxAlloc ≤ size then unsupported "operator new of 2^63 bytes or more (std::bad_alloc)"
  let c ← chooseInt
  return .ptr (.val (← LHeap.access ‹Who› (.malloc fam size 16 true c)))

/-- Run the heap built-in `f` (external declaration `dc`, environment frame `e`) on the arguments
`prelude` checked. A failing `malloc`, `calloc` or `realloc` sets `errno` (`errnoSet`). -/
def execAlloc (cfg : SemCfg) (f : Fn) (e : EnvFrame) (dc : Decl) (args : List Val) : MG H Res := do
  match f, args with
  | .malloc, [n] => do
    let n ← natArg 64 n
    let r ← heapAlloc cfg .malloc n
    -- At size 0 POSIX leaves the result implementation-defined (null or a unique pointer) and
    -- lists EINVAL as a "may fail" error: no required `errno` write. The semantics' fixed fact
    -- (`errno-on-failure-only`) is that it writes none; glibc does (ENOMEM).
    errnoSet e dc (isNullVal r && n != 0)
    return .ret r
  | .calloc, [k, n] => do
    let (k, n) := (← natArg 64 k, ← natArg 64 n)
    let ok ← allocOk cfg (k * n)
    let c ← chooseInt
    -- `Mem.calloc` zeroes every byte eagerly (lazy zero-filled blocks would remove the cap).
    if ok && k * n < 2 ^ 64 then bulkGuard cfg "calloc" (k * n)
    let r ← LHeap.access ‹Who› (.calloc k n ok c)
    errnoSet e dc (decide (r = Ptr.null) && k * n != 0)
    return .ret (.ptr (.val r))
  | .realloc, [p, n] => do
    let n ← natArg 64 n
    -- A pointer without provenance resolved to its contributor's block (docs: pointers, "Resolving
    -- a pointer made from an integer").
    let p ← (← p.asPtr).resolveP 0
    -- A pointer equal to null is null: `realloc` of it is `malloc` (`deallocArg`).
    let p := deallocArg (← p.fixedR) p
    -- `realloc(p, 0)` of a non-null `p`: C17 7.22.3p1 leaves the size 0 implementation-defined;
    -- glibc's manual: "if newsize is zero `realloc` frees the block and returns `NULL`" (the named
    -- target fact `realloc-zero-frees`). So `free`'s checks and free (`freeChecked`: C17
    -- 7.22.3.5p3's UB for a pointer `malloc` did not return or a freed one is `free`'s, 7.22.3.3p2),
    -- then null; no failure, so no `errno` (`errnoSet`).
    if n = 0 && !isNullArg p then
      freeChecked dc .malloc p e.attrs.noreturn
      return .ret (.ptr (.val Ptr.null))
    -- The old block's bytes, given back when `realloc` succeeds (`Mem.realloc` places the new
    -- block as if the old one were already freed).
    let old : Nat ← match p with
      | .val q => do
        match ← LHeap.access ‹Who› (.fixedOf q.blk) with
        | some k =>
          let l ← LHeap.access ‹Who› (.liveOf q.blk)
          pure (if q ≠ Ptr.null ∧ k.kind = .heap .malloc ∧ l.live = .alive then k.size else 0)
        | none => pure 0
      | _ => pure 0
    let ok ← allocOk cfg n old <&> (· && n < Mem.maxAlloc)
    let count := min old n
    -- Read before freeing the source (C17 7.22.3.5p2: the contents are copied, then the old object
    -- is deallocated), so that the read's decided UB comes before the free's verdicts (an
    -- UB for a function's `nofree`, `checkFree`). Failure and a null source copy no bytes.
    -- A read only a right `none` forbids passes (`checkEffect`'s deferred form): UB at the end,
    -- after the call's other checks (`readNone`, from the state before the read).
    let s₀ ← get
    let nr ← pure (if ok && n < Mem.maxAlloc && count != 0 then readNone s₀ p count else none)
    let ur ← if ok && n < Mem.maxAlloc && count != 0 then checkEffect p count false true
      else pure []
    -- A successful `realloc` frees the old block (size 0 of a non-null block is handled above).
    -- Off the success path (a failure, or `realloc(null, 0)`, `malloc(0)`) nothing is freed: only
    -- the family check, so that `Mem.realloc`'s family UB is not reached where C++ leaves the
    -- family open (`cxxUnsettled`).
    let cut := if ok && n != 0 then s₀.extFreeCutAt? p else none
    let why ← freeGuard dc (paramAt dc.paramAttrs 0) p (some .malloc) none (ok && n != 0)
      e.attrs.noreturn
    -- The UB the step decides whatever the copy does, in its order (`noreturn` with a read only a
    -- right `none` forbids, that read, the callback cut for a free a live external call's `nofree`
    -- forbids, `StG.extFreeCutAt?`, a free only a function's `nofree` forbids), before the copy:
    -- none of it reads the copy, and off the success path none of it arises (the copy is then
    -- empty and nothing is freed). Terms, not `do` branches.
    let _ ← (if e.attrs.noreturn && nr.isSome then ub s!"@{dc.name} returned, but is noreturn"
      else pure () : MG H Unit)
    let _ ← (match nr with | some w => ub w | none => pure () : MG H Unit)
    let _ ← (match cut with
      | some c => throw (.cut c)
      | none => pure () : MG H Unit)
    let _ ← (match why with | some w => ub w | none => pure () : MG H Unit)
    -- The interpreter-only cap on the copy, after the step's decided UB: over it the call would
    -- succeed (no `errno`) and return, which `noreturn` forbids (`builtinResult`).
    let _ ← (if e.attrs.noreturn &&
        cfg.bulkLimit.any (· < if ok && n < Mem.maxAlloc && count != 0 then count else 0) then
        ub s!"@{dc.name} returned, but is noreturn"
      else pure () : MG H Unit)
    bulkGuard cfg "realloc" (if ok && n < Mem.maxAlloc && count != 0 then count else 0)
    let c ← chooseInt
    let r ← LHeap.access ‹Who› (.realloc p n ok c)
    unless ur.isEmpty do
      LHeap.access ‹Who› (.maskCopied (.val r) p ur)
    errnoSet e dc (decide (r = Ptr.null) && n != 0)
    return .ret (.ptr (.val r))
  | .free, [p] => do freeChecked dc .malloc (← p.asPtr) e.attrs.noreturn; return .ret .unit
  | .new, [n] => return .ret (← newAlloc cfg .new (← natArg 64 n))
  | .newArr, [n] => return .ret (← newAlloc cfg .newArr (← natArg 64 n))
  | .delete, [p] => do deleteChecked dc .new (← p.asPtr) none e.attrs.noreturn; return .ret .unit
  | .deleteArr, [p] => do deleteChecked dc .newArr (← p.asPtr) none e.attrs.noreturn; return .ret .unit
  -- The sized forms: as `delete`/`delete[]`, given the size the allocation asked for
  -- (`deleteChecked`).
  | .deleteSized, [p, n] => do
    let n ← natArg 64 n
    deleteChecked dc .new (← p.asPtr) (some n) e.attrs.noreturn; return .ret .unit
  | .deleteArrSized, [p, n] => do
    let n ← natArg 64 n
    deleteChecked dc .newArr (← p.asPtr) (some n) e.attrs.noreturn; return .ret .unit
  | _, _ => throwIllFormed "library call: arguments do not match the prototype"

/-- glibc's `__assert_fail` message without the program name, as bytes:
``file:line: function: Assertion `assertion' failed.`` and a newline, `function: ` left out when
there is no function name. -/
def assertMessage (ex file : List UInt8) (line : Nat) (fn : Option (List UInt8)) : List UInt8 :=
  let b (t : String) : List UInt8 := t.toList.map (·.toNat.toUInt8)
  file ++ b s!":{line}: " ++ (fn.map (· ++ b ": ")).getD [] ++ b "Assertion `" ++ ex ++
    b "' failed.\n"

/-- Run the built-in `f` that ends the program on the arguments `prelude` checked: `exit` begins
exit processing (`Res.exit`); `abort`, `std::terminate` and `__assert_fail` emit `signaled 6`,
`abort()`'s death by `SIGABRT`, and end it with a trap (`Res.trap`), which `envStep` raises once the
call's `unsupported` answers are (`pending`). -/
def execEnd (f : Fn) (args : List Val) : MG H Res := do
  match f, args with
  | .exit, [c] => do
    match ← c.asInt 32 with
    | .val x => return .exit x
    | .poison => ub "poison argument to a library function"
  | .abort, [] | .terminate, [] => do
    SemM.emit (.signaled 6)
    return .trap
  | .assertFail, [ex, file, line, fn] => do
    -- glibc's `__assert_fail` (the LSB's interface behind C17 7.2.1.1p2's `assert`): the
    -- assertion's text, the source file, the line (`%u`) and the enclosing function, which a null
    -- `function` leaves out, on standard error; then `abort` (C17 7.22.4.1).
    -- A read only a right `none` forbids passes, and the call answers UB (LLVM's reading,
    -- `noneReadWhy`) before it aborts, after the other UB it decides (`cStrNone`, from the state
    -- before the reads).
    let s₀ ← get
    let exp ← ex.asPtr
    let ex ← cStr exp none true
    let filep ← file.asPtr
    let file ← cStr filep none true
    let line ← natArg 32 line
    let fp ← fn.asPtr
    let fn ← if isNullArg fp then pure none else do
      let bs ← cStr fp none true
      pure (some bs)
    let nr ← pure (((cStrNone s₀ exp ex.length).orElse fun _ =>
      cStrNone s₀ filep file.length).orElse fun _ => fn.bind fun bs => cStrNone s₀ fp bs.length)
    -- The write may fail as any output's (`writeOrFail`'s rule, on standard error): one
    -- environment answer, a prefix C leaves unspecified (`writtenPrefix`). The event is emitted
    -- either way, and the program aborts whatever was written.
    let k ← chooseEnv
    emitTo (← outTarget 2) (writtenPrefix k (assertMessage ex file line fn))
    let _ ← (match nr with | some w => ub w | none => pure () : MG H Unit)
    SemM.emit (.signaled 6)
    return .trap
  | _, _ => throwIllFormed "library call: arguments do not match the prototype"

end Libc

end LLVM2Lean.IR
