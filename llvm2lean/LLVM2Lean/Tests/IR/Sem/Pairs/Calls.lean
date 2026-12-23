import LLVM2Lean.Tests.IR.Sem.Pairs.Run
import LLVM2Lean.Tests.IR.Sem.Pairs.Memory

/-!
# UB/control pairs: controls for the programs of `calls/`

The programs of `LLVM2Lean/Tests/IR/Sem/calls/` (run with their verdicts in `BasedOn.lean`, `Abi.lean` and
`Libc.lean`) that expect UB have a defined variant here. Each pair is the program itself as the UB
side, also checked for the message of the check it pins, and a control `calls_X.ok.ll`: the smallest
change that keeps the construct and removes the violation. The programs that expect a value (`t6`,
`t7`, `returned_*`, `nf.O1`, `nofree_param`, `ro_glob.O1`, `sret.O1`, `bv_ign2_main`, `dor_*`,
`va.O1`, `ub_s`, `musttail_byval`, `vb.O1`, `v_fwd.O1`) are controls already; `ub_gp`/`ub_gq` have
`ub_s`; `t10`, `t10b` and `g4` are `unsupported`, not UB. -/

namespace LLVM2Lean.Tests.IR.Sem.Pairs.Calls

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.Pairs

/-! ## C strings read by built-ins are the caller's accesses (`Libc.cStr`) -/

/-- `strlen` through a `writeonly` parameter: the bytes it reads before the function writes them
are poison (LangRef `memory`, `Act.unreadAt`), and a C string with a poison byte is UB; the
control's parameter is `readonly`. -/
def t1 : Pair := ⟨include_str "../calls/t1.ll", include_str "calls_t1.ok.ll"⟩
#guard ubWith "C string: a byte is poison" t1.ub
#guard verdict t1.ok == .ret 3

/-- `strlen` through a `captures(none)` root after its call; the control passes `@s` itself. -/
def t2 : Pair := ⟨include_str "../calls/t2.ll", include_str "calls_t2.ok.ll"⟩
#guard ubWith "captures: an access through the argument after the call ended" t2.ub
#guard verdict t2.ok == .ret 3

/-- `strlen` under `memory(none)`; the control is `memory(read)`. -/
def t3c : Pair := ⟨include_str "../calls/t3c.ll", include_str "calls_t3c.ok.ll"⟩
#guard ubWith "memory(...): the function reads memory it may not access" t3c.ub
#guard verdict t3c.ok == .ret 3

/-- `strlen` of unmarked `initializes` bytes, which read as poison; the control stores the string
through the parameter first. -/
def t11 : Pair := ⟨include_str "../calls/t11.ll", include_str "calls_t11.ok.ll"⟩
#guard ubWith "C string: a byte is poison" t11.ub
#guard verdict t11.ok == .ret 3

/-- `puts` through a `writeonly` parameter (poison bytes, as for `t1`); the control's is
`readonly` and prints. -/
def p1Puts : Pair := ⟨include_str "../calls/p1_puts.ll", include_str "calls_p1_puts.ok.ll"⟩
#guard ubWith "C string: a byte is poison" p1Puts.ub
#guard verdict p1Puts.ok == .ret 0
#guard stdout p1Puts.ok == "abc\n"

/-- `printf("%s")` under `memory(none)`; the control drops it and prints. `printf` writes
inaccessible memory (its I/O), which `memory(none)` excludes first (`Libc.prelude`); with
inaccessible memory allowed, its read of the string is under a right `none`, which LangRef gives no
consequence but LLVM 23.1.6 exploits: UB (`Libc.readNone`, it was `unsupported`; docs: readings of
LangRef, "Reads under a memory(...) right none"). -/
def p1Ps : Pair := ⟨include_str "../calls/p1_ps.ll", include_str "calls_p1_ps.ok.ll"⟩
#guard ubWith "memory(...): @printf accesses inaccessible memory" p1Ps.ub
#guard match verdict (p1Ps.ub.replace "memory(none)" "memory(inaccessiblemem: readwrite)") with
  | .ub why => hasSub why "gives the right none"
  | _ => false
#guard verdict p1Ps.ok == .ret 3
#guard stdout p1Ps.ok == "abc"

/-- `printf("%n")` through a `readonly` parameter; the control's parameter is plain, so `%n`
stores the 0 characters written over the 7. -/
def p1Pn : Pair := ⟨include_str "../calls/p1_pn.ll", include_str "calls_p1_pn.ok.ll"⟩
#guard ubWith "readonly: a store through the parameter" p1Pn.ub
#guard verdict p1Pn.ok == .ret 0

/-! ## `initializes` -/

/-- libc `memmove` reads its source, unmarked `initializes` bytes, before writing; the control
stores the range first, so byte 2 is the old byte 1. -/
def t8 : Pair := ⟨include_str "../calls/t8.ll", include_str "calls_t8.ok.ll"⟩
#guard ubWith "argument 0 violates noundef" t8.ub
#guard ubWith "violates noundef" t8.ub (fname := "main2")
#guard verdict t8.ok == .ret 2

/-! ## The `byval` copy and the `writable` store-back are the caller's accesses

A `byval` copy's read that only the caller's `memory(...)` or a `readnone` root forbids is
`unsupported` (`byvalForbidden`; docs: attributes and operand bundles, "byval copies"): LangRef does
not say whose rights judge the copy. The rules that judge the read whoever makes it (an ended
`captures(none)` argument, `inrange`, the `noalias` shadows, the records) stay UB. A `writable`
store-back is the caller's write. -/

/-- The `byval` copy from a `memory(none)` caller; the control is `memory(read)`. -/
def t9 : Pair := ⟨include_str "../calls/t9.ll", include_str "calls_t9.ok.ll"⟩
#guard Memory.unsuppWith
  "a byval copy of memory that the caller's memory(...) or a readnone" t9.ub
#guard verdict t9.ok == .ret 7

/-- The copy through a `readnone` parameter; the control's is `readonly`. -/
def t9b : Pair := ⟨include_str "../calls/t9b.ll", include_str "calls_t9b.ok.ll"⟩
#guard Memory.unsuppWith
  "a byval copy of memory that the caller's memory(...) or a readnone" t9b.ub
#guard verdict t9b.ok == .ret 7

/-- The copy through a `captures(none)` root after its call; the control copies `%a` itself. -/
def t9c : Pair := ⟨include_str "../calls/t9c.ll", include_str "calls_t9c.ok.ll"⟩
#guard ubWith "captures: an access through the argument after the call ended" t9c.ub
#guard verdict t9c.ok == .ret 7

/-- A `memory(none)` caller copying a global; the control is `memory(read)`: 1 + 2. -/
def byvalMem : Pair := ⟨include_str "../calls/byval_mem.ll", include_str "calls_byval_mem.ok.ll"⟩
#guard Memory.unsuppWith
  "a byval copy of memory that the caller's memory(...) or a readnone" byvalMem.ub
#guard verdict byvalMem.ok == .ret 3

/-- The copy reads unmarked `initializes` bytes as poison; the control stores the range first. -/
def byvalInit : Pair := ⟨include_str "../calls/byval_init.ll", include_str "calls_byval_init.ok.ll"⟩
#guard ubWith "br on poison" byvalInit.ub
#guard verdict byvalInit.ok == .ret 1

/-- The copy through a `captures(none)` root after its call; the control copies `%a` itself. -/
def byvalCapt : Pair := ⟨include_str "../calls/byval_capt.ll", include_str "calls_byval_capt.ok.ll"⟩
#guard ubWith "captures: an access through the argument after the call ended" byvalCapt.ub
#guard verdict byvalCapt.ok == .ret 5

/-- The `writable` store-back through a `readonly` parameter; the control's is plain. -/
def writableRo : Pair := ⟨include_str "../calls/writable_ro.ll", include_str "calls_writable_ro.ok.ll"⟩
#guard ubWith "readonly: a store through the parameter" writableRo.ub
#guard verdict writableRo.ok == .ret 7

/-- The copy through a `readnone` parameter; the control's is `readonly`. -/
def byvalReadnone : Pair :=
  ⟨include_str "../calls/byval_readnone.ll", include_str "calls_byval_readnone.ok.ll"⟩
#guard Memory.unsuppWith
  "a byval copy of memory that the caller's memory(...) or a readnone" byvalReadnone.ub
#guard verdict byvalReadnone.ok == .ret 7

/-- A `memory(none)` caller copying `@G`; the control is `memory(read)`. -/
def byvalMemnone : Pair :=
  ⟨include_str "../calls/byval_memnone.ll", include_str "calls_byval_memnone.ok.ll"⟩
#guard Memory.unsuppWith
  "a byval copy of memory that the caller's memory(...) or a readnone" byvalMemnone.ub
#guard verdict byvalMemnone.ok == .ret 7

/-- The callee's `memory(none)` means it cannot read its copy, which LLVM uses to infer
`memory(none)` for the caller; the copy under it is `unsupported` (`byvalForbidden`). The control's
caller is `memory(read)`. -/
def faMain : Pair := ⟨include_str "../calls/fa_main.ll", include_str "calls_fa_main.ok.ll"⟩
#guard Memory.unsuppWith
  "a byval copy of memory that the caller's memory(...) or a readnone" faMain.ub
#guard verdict faMain.ok == .ret 3

/-- No longer an incompleteness: with a callee that only writes its copy, LLVM infers
`memory(write, argmem: none)` for the caller, whose copy is then a read before its write, poison
rather than UB (LangRef `memory`); the program is defined, as natively. -/
def fa3Main : String := include_str "../calls/fa3_main.ll"
#guard verdict fa3Main == .ret 0

/-! ## A `tail` memory intrinsic hides the `byval` copies -/

/-- The run answers `unsupported`, and its message contains `needle`. -/
def unsuppWith (needle src : String) (fname := "main") : Bool :=
  match verdict src (fname := fname) with
  | .unsupported why => hasSub why needle
  | _ => false

/-- A `tail` `llvm.memcpy` from the function's `byval` copy: a load from a block the `tail` call
hides, which LangRef does not decide (`unsupported`, `Mem.hiddenRead`); the control's call is not
`tail` (as `Abi.lean`'s inline control). -/
def tailIntr : Pair := ⟨include_str "../calls/tail_intr.ll", include_str "calls_tail_intr.ok.ll"⟩
#guard unsuppWith "load from a caller's stack during a tail call" tailIntr.ub
#guard verdict tailIntr.ok == .ret 4

/-- The same with the copy as the source operand; the control's call is not `tail`. The file's
`main2` reads `@g`'s own `alloca` under `tail`: UB, since LLVM reads a `tail` call without a
`byval` argument as not accessing the caller's `alloca`s (`Mem.tailAllocaMsg`,
`corpus/llvm-readings/c44-tail-memcpy.ll`), while the `byval` copy stays `unsupported`. -/
def tailMemcpyByval : Pair :=
  ⟨include_str "../calls/tail_memcpy_byval.ll", include_str "calls_tail_memcpy_byval.ok.ll"⟩
#guard unsuppWith "load from a caller's stack during a tail call" tailMemcpyByval.ub
#guard ubWith "load from a caller's alloca during a tail call" tailMemcpyByval.ub
  (fname := "main2")
#guard verdict tailMemcpyByval.ok == .ret 7

/-! ## An exit handler taking `byval`, `dead_on_return` on a declaration, `byval` without `align` -/

/-- An exit handler (`__cxa_atexit`) taking `byval`: the runtime passes the pointer itself, so the
attribute is on one side of the call only, which LangRef leaves to the target ("may be undefined"):
`unsupported`, as for a start routine; the control's handler takes the pointer and prints
`7 + 60`. -/
def atexitByval : Pair :=
  ⟨include_str "../calls/atexit_byval.ll", include_str "calls_atexit_byval.ok.ll"⟩
#guard unsuppWith "exit handler: ABI attributes the runtime's call does not pass: argument 0: \
  byval on one side of the call only" atexitByval.ub
-- Any other ABI attribute on the handler's parameter is refused too (it ran before).
#guard unsuppWith "exit handler: ABI attributes the runtime's call does not pass: argument 0"
  (atexitByval.ok.replace "define void @h(ptr %p)" "define void @h(ptr inreg %p)")
-- A `writable` parameter: the runtime's store-back is not modelled.
#guard unsuppWith "exit handler with a writable parameter"
  (atexitByval.ok.replace "define void @h(ptr %p)"
    "define void @h(ptr writable dereferenceable(4) %p)")
#guard verdict atexitByval.ok == .ret 0
#guard stdout atexitByval.ok == "C"

/-- `dead_on_return` on a declaration: the environment frame poisons the memory; the control's
declaration has no attribute. -/
def declDor : Pair := ⟨include_str "../calls/decl_dor.ll", include_str "calls_decl_dor.ok.ll"⟩
#guard ubWith "br on poison" declDor.ub
#guard verdict declDor.ok == .ret 1

/-- `byval` without `align` is `unsupported` (a target-specific alignment), not UB; the control
gives it an `align` and an aligned source. -/
def byvalNoalign : Pair :=
  ⟨include_str "../calls/byval_noalign.ll", include_str "calls_byval_noalign.ok.ll"⟩
#guard verdict byvalNoalign.ub ==
  .unsupported "argument 0: byval without align (a target-specific alignment)"
#guard verdict byvalNoalign.ok == .ret 4

end LLVM2Lean.Tests.IR.Sem.Pairs.Calls
