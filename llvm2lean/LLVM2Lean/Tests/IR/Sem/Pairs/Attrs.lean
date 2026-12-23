import LLVM2Lean.Tests.IR.Sem.Pairs.Run
import LLVM2Lean.Tests.IR.Sem.Pairs.Memory

/-!
# UB/control pairs: attributes llubi does not check

The attribute checks that llubi 23.1.3 does not make (docs: attributes and operand bundles, "Where
attributes are checked"; limits, "What llubi does not check"): on each UB side llubi returns a value
(`Pairs.lean` has its verdicts), so only these pairs stand between the semantics and a mutant that
drops the check (docs: fidelity, "llubi as the reference oracle"). Each pair: the UB side with the
message of the check that fires, the control's value. For a check that makes a value poison
(`dead_on_*`, `initializes`), the UB side turns the poison into UB with a branch or a `noundef` use,
and the same file without the attribute is defined (`without`).
-/

namespace LLVM2Lean.Tests.IR.Sem.Pairs.Attrs

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.Pairs

/-! ## No-op call-site obligations are rejected before lowering -/

/-- The no-op intrinsic and both assembly forms have defined attribute-free controls. -/
def noopCalls : List String :=
  ["@llvm.donothing()", "asm sideeffect \"\", \"~{memory}\"()",
   "asm \"\", \"~{memory}\"()"]

def noopSrc (call attrs : String) : String :=
  "declare void @llvm.donothing()\ndefine i32 @main() {\n  call void " ++ call ++ " " ++ attrs ++
    "\n  ret i32 7\n}"

#guard noopCalls.all fun call =>
  (match verdict (noopSrc call "noreturn") with
    | .rejected why => hasSub why "unsupported noreturn"
    | _ => false) && verdict (noopSrc call "") == .ret 7 &&
      verdict (noopSrc call "nounwind willreturn") == .ret 7

/-! ## Return attributes and function attributes checked at the callee's exit (`Step.leave`) -/

/-- `returned` on a definition's parameter: the callee returns 5, not its argument 3. LangRef gives
a broken `returned` no consequence (`LangRef c46feed:1629-1630`), but LLVM 23.1.6 replaces the
call's result by the argument (InstCombine, `InstCombineCalls.cpp:5026-5031`;
`corpus/stage0/coverage/returned_mismatch.ll`: 4 becomes 3), so the call is UB (a recorded
reading, it was `unsupported`; docs: readings of LangRef, "A result other than the returned
argument"), judged in the caller after its checks of the result (`CalleeLate.retdBad`). -/
def returned : Pair := ⟨include_str "returned.ub.ll", include_str "returned.ok.ll"⟩
#guard ubWith "returned: the result is not the argument" returned.ub
#guard verdict returned.ok == .ret 3

/-- `returned` on a call-site argument (`returnedArgsBad`): UB, LLVM's reading as above (it was
`unsupported`), after the result's checks (`callResult`). -/
def returnedSite : Pair := ⟨include_str "returned_site.ub.ll", include_str "returned_site.ok.ll"⟩
#guard ubWith "returned: the call's result is not its argument" returnedSite.ub
#guard verdict returnedSite.ok == .ret 3

/-- The entry function's own `noundef range(i32 0, 4)`: returning 7 is UB here, as
any function's return; llubi checks a callee's return attributes in its caller, so never
`@main`'s, and exits 7 (allowlist rule 5, keyed on the message naming `@main`). The control returns
3; without `range` the return is poison, not UB. -/
def retMain : Pair := ⟨include_str "ret_main.ub.ll", include_str "ret_main.ok.ll"⟩
#guard ubWith "return value of @main violates noundef" retMain.ub
#guard verdict retMain.ok == .ret 3
#guard verdict (without retMain.ub "range(i32 0, 4) ") == .ret 7
#guard verdict (without retMain.ub "noundef ") == .other

/-- A call-site `range` with the `noundef` of a declaration that no built-in implements (on an
environment frame, `EnvFrame.step`): the environment's result satisfies the declaration alone
(`envVal`; the zero oracle answers 0), and the call site's `[1, 2)` makes it poison, which the
declaration's `noundef` makes UB in the caller. The control's range holds 0. llubi rejects the
unknown call. -/
def retEnvSiteRange : Pair :=
  ⟨include_str "ret_env_site_range.ub.ll", include_str "ret_env_site_range.ok.ll"⟩
#guard ubWith "call result violates noundef" retEnvSiteRange.ub
#guard verdict retEnvSiteRange.ok == .ret 5
#guard verdict (without retEnvSiteRange.ub "noundef ") == .ret 5

/-- `noreturn` on a definition: returning is UB; the control ends the program with `exit(7)`. -/
def noreturn : Pair := ⟨include_str "noreturn.ub.ll", include_str "noreturn.ok.ll"⟩
#guard ubWith "return from a noreturn function" noreturn.ub
#guard verdict noreturn.ok == .exit 7

/-- `noreturn` on a call site (`callResult`). -/
def noreturnSite : Pair := ⟨include_str "noreturn_site.ub.ll", include_str "noreturn_site.ok.ll"⟩
#guard ubWith "a noreturn call returned" noreturnSite.ub
#guard verdict noreturnSite.ok == .exit 7

/-- `nounwind`: a C++ exception (`__cxa_throw`) unwinds out of a `nounwind` function; the control
drops the attribute and `main` catches it (9). A `resume` of a hand-made `{ ptr, i32 }` is UB for
another reason now ("resume: not an exception object"), so it would not pin `nounwind`. -/
def nounwind : Pair := ⟨include_str "nounwind.ub.ll", include_str "nounwind.ok.ll"⟩
#guard ubWith "unwinding out of a nounwind function" nounwind.ub
#guard verdict nounwind.ok == .ret 9

/-- `nounwind` on a call site (`invoke … nounwind`): the callee, itself not `nounwind`, throws
through it; the control's `invoke` has no attribute. -/
def nounwindSite : Pair := ⟨include_str "nounwind_site.ub.ll", include_str "nounwind_site.ok.ll"⟩
#guard ubWith "a nounwind call unwound" nounwindSite.ub
#guard verdict nounwindSite.ok == .ret 9

/-- `norecurse` (`enterActive`): `@f(1)` calls `@f(0)`; the control calls `@f(0)` only. LangRef
states no consequence for the violation (`LangRef c46feed:2520-2523`), but LLVM 23.1.6 localises
the globals of a `norecurse` function (GlobalOpt, `GlobalOpt.cpp:1482-1489`;
`corpus/stage0/coverage/norecurse_cycle.ll`: 0 becomes 2): UB, a recorded reading (it was
`unsupported`; docs: readings of LangRef, "norecurse cycles on the call stack"). -/
def norecurse : Pair := ⟨include_str "norecurse.ub.ll", include_str "norecurse.ok.ll"⟩
#guard ubWith "norecurse: f is on a cycle of the call graph" norecurse.ub
#guard verdict norecurse.ok == .ret 0

/-! ## `memory(...)` (`Act.forbids`, `checkEffect`) -/

/-- The run is `unsupported`, and its message contains `needle`. -/
def unsupportedHas (needle src : String) : Bool :=
  match verdict src with
  | .unsupported what => hasSub what needle
  | _ => false

/-- `memory(none)` reading a global; the control reads a constant (always allowed, LangRef). LangRef
gives a read under `none` no consequence ("No reads or writes to the location are observed outside
the function", `LangRef c46feed:2341-2342`), but LLVM 23.1.6 reads a `memory(none)` function as
reading nothing (EarlyCSE, `EarlyCSE.cpp:131`; `corpus/stage0/coverage/memnone_read.ll`: 2
becomes 0): UB (`StG.noneRead`, it was `unsupported`; docs: readings of LangRef, "Reads under a
memory(...) right none"), after the read's own checks (`poisonInits`). -/
def memoryNone : Pair := ⟨include_str "memory_none.ub.ll", include_str "memory_none.ok.ll"⟩
#guard ubWith "memory(...): the function reads memory its memory(...) gives the right none"
  memoryNone.ub
#guard verdict memoryNone.ok == .ret 7

/-- A read under `memory(none)` that is also misaligned: the load's own UB comes first. -/
def memoryNoneMisaligned : String := "
@g = global [2 x i32] [i32 7, i32 8], align 4
define i32 @f() memory(none) {
  %p = getelementptr i8, ptr @g, i64 1
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}"
#guard match verdict memoryNoneMisaligned with
  | .ub why => hasSub why "misaligned"
  | _ => false

/-- A read under `memory(none)` out of its block's bounds: the load's own UB comes first. -/
def memoryNoneOob : String := "
@g = global i32 7, align 4
define i32 @f() memory(none) {
  %p = getelementptr i8, ptr @g, i64 2
  %v = load i32, ptr %p, align 1
  ret i32 %v
}
define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}"
#guard match verdict memoryNoneOob with
  | .ub why => hasSub why "out-of-bounds"
  | _ => false

/-- A read under `memory(none)` through a `readnone` parameter: the parameter's UB (LangRef
`readnone`) comes first. -/
def memoryNoneReadnone : String := "
@g = global i32 7, align 4
define i32 @f(ptr readnone %p) memory(none) {
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define i32 @main() {
  %r = call i32 @f(ptr @g)
  ret i32 %r
}"
#guard match verdict memoryNoneReadnone with
  | .ub why => hasSub why "readnone"
  | _ => false

/-- `llvm.memcpy` under `memory(none)`: its read is `unsupported` only after its write, which the
right `none` makes UB (a write under `none`, as under `read`, `LangRef c46feed:2334-2335`). -/
def memoryNoneMemcpy : String := "
@g = global i32 7, align 4
@h = global i32 0, align 4
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @f() memory(none) {
  call void @llvm.memcpy.p0.p0.i64(ptr @h, ptr @g, i64 4, i1 false)
  ret i32 0
}
define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}"
#guard match verdict memoryNoneMemcpy with
  | .ub why => hasSub why "writes memory it may not access"
  | _ => false

/-- A read under `memory(none)` of the function's own `alloca`: exempt (LangRef: "It is always
valid to read and write allocas"), defined. -/
def memoryNoneAlloca : String := "
define i32 @f() memory(none) {
  %a = alloca i32, align 4
  store i32 5, ptr %a, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}"
#guard verdict memoryNoneAlloca == .ret 5

/-- `memory(read)` writing a global; the control only reads it. -/
def memoryRead : Pair := ⟨include_str "memory_read.ub.ll", include_str "memory_read.ok.ll"⟩
#guard ubWith "memory(...): the function writes memory it may not access" memoryRead.ub
#guard verdict memoryRead.ok == .ret 7

/-- `memory(write)` reading a global before writing it: poison (LangRef `memory`, "Reading the
location prior to writing it results in a poison value"; `Act.unreadAt`), and the function
branches on it; the control only writes. A read after the function's own write reads what it
wrote (`memory_write_reread`). -/
def memoryWrite : Pair := ⟨include_str "memory_write.ub.ll", include_str "memory_write.ok.ll"⟩
#guard ubWith "br on poison" memoryWrite.ub
#guard verdict memoryWrite.ok == .ret 9
#guard verdict (include_str "memory_write_reread.ok.ll") == .ret 9

/-- `memory(write)`: the read before the write is poison for that read only (`checkEffect`'s mask,
`Mem.maskUnread`): `@f` returns what it read and `main` branches on it; the control branches on
`main`'s own load of the global after the call, which keeps its 7 ("Only writes to the location are
observable outside the function call", LangRef `memory`): the poison is not written into memory.
The same through a `writeonly` parameter (`writeonly_unread`). -/
def memoryWriteUnread : Pair :=
  ⟨include_str "memory_write_unread.ub.ll", include_str "memory_write_unread.ok.ll"⟩
#guard ubWith "br on poison" memoryWriteUnread.ub
#guard verdict memoryWriteUnread.ok == .ret 1
#guard verdict (include_str "writeonly_unread.ok.ll") == .ret 4

-- Regression (LICM, `LICM/scalar-promote.ll`
-- `test_hoistable_existing_load_sinkable_store_writeonly`, reduced): LICM hoists a load out of a
-- loop that never runs, in a `memory(write)` function, so the target reads before any write where
-- the source reads nothing. Both return the 5 of `main`'s buffer: the hoisted read's poison does
-- not reach memory. A target returning poison would be a false alarm against a correct
-- optimisation.
#guard verdict (include_str "licm_write_unread_src.ok.ll") == .ret 5
#guard verdict (include_str "licm_write_unread.ok.ll") == .ret 5

/-- `memory(...)` on a call site, met with the callee's (docs: attributes and operand bundles, "The
effect check"). -/
def memorySite : Pair := ⟨include_str "memory_site.ub.ll", include_str "memory_site.ok.ll"⟩
#guard ubWith "memory(...): the function reads memory its memory(...) gives the right none"
  memorySite.ub
#guard verdict memorySite.ok == .ret 7

/-- `memory(argmem: read)`: a store through the pointer argument (argument memory, told apart by
"based on" roots, `bindRoots`); the control only loads through it. -/
def memoryArgmem : Pair := ⟨include_str "memory_argmem.ub.ll", include_str "memory_argmem.ok.ll"⟩
#guard ubWith "memory(...): the function writes memory it may not access" memoryArgmem.ub
#guard verdict memoryArgmem.ok == .ret 6

/-! ## Built-ins returning an argument capture its address and full provenance -/

def builtinCaptureSrc (fn attrs : String) : String :=
  let sourceTy := if fn == "memset" then "i32" else "ptr"
  let source := if fn == "memset" then "i32 1" else "ptr %s"
  "declare ptr @" ++ fn ++ "(ptr " ++ attrs ++ ", " ++ sourceTy ++ ", i64)\n" ++
  "define i32 @main() {\n" ++
  "  %d = alloca i32\n  %s = alloca i32\n  store i32 1, ptr %s\n" ++
  "  %r = call ptr @" ++ fn ++ "(ptr %d, " ++ source ++ ", i64 4)\n" ++
  "  store i32 2, ptr %r\n  %v = load i32, ptr %d\n  ret i32 %v\n}"

#guard (["memcpy", "memmove", "memset"].all fun fn =>
  ["none", "address_is_null", "address", "read_provenance", "provenance",
    "address_is_null, read_provenance", "address_is_null, provenance",
    "address, read_provenance"].all fun clause =>
    ubWith "captures(…) without full capture"
      (builtinCaptureSrc fn ("captures(" ++ clause ++ ")")))
#guard (["memcpy", "memmove", "memset"].all fun fn =>
  ["", "captures(address, provenance)", "captures(ret: address, provenance)",
    "captures(address_is_null, ret: address, provenance)",
    "captures(address, provenance, ret: address)"].all fun attrs =>
    verdict (builtinCaptureSrc fn attrs) == .ret 2)

/-! ## Parameter attributes checked through "based on" roots (`rootsForbid`, `ParamShadow`) -/

/-- `captures(none)`: an access through the copy the callee kept, after the call; the control
reads through the caller's own pointer. -/
def captures : Pair := ⟨include_str "captures.ub.ll", include_str "captures.ok.ll"⟩
#guard ubWith "captures: an access through the argument after the call ended" captures.ub
#guard verdict captures.ok == .ret 5

/-- `captures(read_provenance)`: a store through the kept copy after the call; the control loads. -/
def capturesReadProv : Pair :=
  ⟨include_str "captures_readprov.ub.ll", include_str "captures_readprov.ok.ll"⟩
#guard ubWith "captures(read_provenance): a store through the argument after the call ended"
  capturesReadProv.ub
#guard verdict capturesReadProv.ok == .ret 5

/-- `readonly`: a store through the parameter; the control loads through it and stores to the
same object through another parameter ("through this pointer argument"): 4 + 1. -/
def readonly : Pair := ⟨include_str "readonly.ub.ll", include_str "readonly.ok.ll"⟩
#guard ubWith "readonly: a store through the parameter" readonly.ub
#guard verdict readonly.ok == .ret 5

/-- `writeonly`: a load through the parameter before any write, poison as under `memory(write)`
(LangRef `writeonly`: "understood in the same way as the `memory(write)` attribute"), and the
callee branches on it; the control only stores. A load after the callee's own store reads what it
stored (`writeonly_reread`). -/
def writeonly : Pair := ⟨include_str "writeonly.ub.ll", include_str "writeonly.ok.ll"⟩
#guard ubWith "br on poison" writeonly.ub
#guard verdict writeonly.ok == .ret 3
#guard verdict (include_str "writeonly_reread.ok.ll") == .ret 3

/-- `readnone`: a load through the parameter; the control only compares it with null: 0 + 4. -/
def readnone : Pair := ⟨include_str "readnone.ub.ll", include_str "readnone.ok.ll"⟩
#guard ubWith "readnone: an access through the parameter" readnone.ub
#guard verdict readnone.ok == .ret 4

/-- `nofree` on a function (`checkFree`, `Act.forbidsFree`): freeing a block that existed at entry;
the control frees only a block allocated during the call. -/
def nofree : Pair := ⟨include_str "nofree.ub.ll", include_str "nofree.ok.ll"⟩
-- LangRef gives a function's `nofree` no consequence (`LangRef c46feed:2435-2450`), but LLVM
-- 23.1.6 reads an argument of a `nofree` function as never freed (`Value::canBeFreed`;
-- `corpus/stage0/coverage/nofree_fn_free.ll`, where SimplifyCFG hoists a load above the free): a
-- valid free that only it forbids is UB
-- (`StG.fnNofreeOnly`, it was `unsupported`; docs: readings of LangRef, "Frees only a function's
-- nofree forbids").
#guard match verdict nofree.ub with
  | .ub what => hasSub what "nofree: a function frees memory that existed when it was called"
  | _ => false
#guard verdict nofree.ok == .ret 0

/-- A function's `nofree` and a free the C library makes UB by itself (a double free, C17
7.22.3.3p2): the free's own UB comes first, not the `unsupported` of `nofree`. -/
def nofreeDouble : String := "
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr %p) nofree {
  call void @free(ptr %p)
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  call void @free(ptr %m)
  call void @f(ptr %m)
  ret i32 0
}"
#guard match verdict nofreeDouble with
  | .ub why => hasSub why "double free"
  | _ => false

/-- A function's `nofree` and a free of a pointer inside its block (C17 7.22.3.3p2): UB. -/
def nofreeInner : String := "
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr %p) nofree {
  %q = getelementptr i8, ptr %p, i64 1
  call void @free(ptr %q)
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  call void @f(ptr %m)
  ret i32 0
}"
#guard match verdict nofreeInner with
  | .ub why => hasSub why "not the start of its block"
  | _ => false

/-- A function's `nofree` and `operator delete` of a block `malloc` made (another allocator family:
UB by `operator delete`'s precondition, C++ [new.delete.single], the named target fact
`cxx-deallocation`; `Libc.cxxMismatch`), which the function's `nofree`, whose breach has no
consequence in LangRef, does not pre-empt. -/
def nofreeFamily : String := "
declare ptr @malloc(i64)
declare void @_ZdlPv(ptr)
define void @f(ptr %p) nofree {
  call void @_ZdlPv(ptr %p)
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  call void @f(ptr %m)
  ret i32 0
}"
#guard match verdict nofreeFamily with
  | .ub what => hasSub what "another allocation family"
  | _ => false

/-- A function's `nofree` and a parameter's `nofree` on the same free: the parameter's rule, whose
breach LangRef makes UB, names the verdict. -/
def nofreeBoth : String := "
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr nofree %p) nofree {
  call void @free(ptr %p)
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  call void @f(ptr %m)
  ret i32 0
}"
#guard match verdict nofreeBoth with
  | .ub why => hasSub why "nofree parameter"
  | _ => false

/-- Two activations: `@f`'s `nofree` parameter and `@g`'s function `nofree` both forbid `@g`'s free
through `%p`: the parameter's rule, of the outer activation, names the UB (`freeWhyAt` searches the
parameters' rules of every activation first). -/
def nofreeTwoActs : String := "
declare ptr @malloc(i64)
declare void @free(ptr)
define void @g(ptr %p) nofree {
  call void @free(ptr %p)
  ret void
}
define void @f(ptr nofree %p) {
  call void @g(ptr %p)
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  call void @f(ptr %m)
  ret i32 0
}"
#guard match verdict nofreeTwoActs with
  | .ub why => hasSub why "nofree parameter"
  | _ => false

/-- `realloc` under a function's `nofree`: the copy reads the old block before freeing it (C17
7.22.3.5p2), so a read the standard makes UB (through a `readnone` parameter) comes before the
free's `unsupported`; the same through a plain parameter is that `unsupported`. -/
def reallocNofree (attr : String) : String := s!"
declare ptr @realloc(ptr, i64)
declare ptr @malloc(i64)
define ptr @f(ptr {attr} %p) nofree \{
  %q = call ptr @realloc(ptr %p, i64 8)
  ret ptr %q
}
define i32 @main() \{
  %m = call ptr @malloc(i64 4)
  store i32 7, ptr %m
  %q = call ptr @f(ptr %m)
  ret i32 0
}"
#guard match verdict (reallocNofree "readnone") with
  | .ub why => hasSub why "readnone"
  | _ => false
#guard match verdict (reallocNofree "") with
  | .ub what => hasSub what "nofree: a function frees memory that existed when it was called"
  | _ => false

/-- `nofree` on a parameter: freeing through it; the control frees the same block through another
parameter, which is not based on it. -/
def nofreeParam : Pair := ⟨include_str "nofree_param.ub.ll", include_str "nofree_param.ok.ll"⟩
#guard ubWith "nofree: a free through a pointer based on a nofree parameter during the call"
  nofreeParam.ub
#guard verdict nofreeParam.ok == .ret 0

/-- `noalias`: checked under `SemCfg.noaliasExact`, on by default. Off (`SemCfg.relaxed`), it is
a caller assumption (docs: attributes and operand bundles, "noalias as a caller assumption"), so the
UB side returns the aliased store's 1: pinned at the relaxed configuration. -/
def noalias : Pair := ⟨include_str "noalias.ub.ll", include_str "noalias.ok.ll"⟩
#guard ubWith "noalias: a byte modified and accessed both through the parameter and not" noalias.ub
  { noaliasExact := true }
#guard verdict noalias.ok { noaliasExact := true } == .ret 7
#guard verdict noalias.ub SemCfg.relaxed == .ret 1
#guard verdict noalias.ok == .ret 7

/-- `initializes` on a definition's parameter: a load of the range before the store reads poison,
which `noundef` makes UB; the control stores first. -/
def initializes : Pair := ⟨include_str "initializes.ub.ll", include_str "initializes.ok.ll"⟩
#guard ubWith "argument 0 violates noundef" initializes.ub
#guard verdict initializes.ok == .ret 3
#guard verdict (without initializes.ub "initializes((0, 4)) ") == .ret 5

/-- `inrange` (`Root.inr`): a load outside the window; the control loads inside it (`@vt[1]`). -/
def inrange : Pair := ⟨include_str "inrange.ub.ll", include_str "inrange.ok.ll"⟩
#guard ubWith "inrange: an access outside the getelementptr's range" inrange.ub
#guard verdict inrange.ok == .ret 20

/-! ## ABI attributes

(`abiCheck`, `makeCopies`, `poisonArg`, docs: attributes and operand bundles, "ABI attributes agree
at a call") -/

/-- `writable` on a pointer to a constant: the store-back's store check fails; the control passes
a writable global. -/
def writable : Pair := ⟨include_str "writable.ub.ll", include_str "writable.ok.ll"⟩
#guard ubWith "store to read-only memory" writable.ub
#guard verdict writable.ok == .ret 1

/-- `dead_on_unwind`: the callee writes through the parameter and throws, so the memory is poison
in the landing pad; the control is the same callee returning normally. -/
def deadOnUnwind : Pair := ⟨include_str "dead_on_unwind.ub.ll", include_str "dead_on_unwind.ok.ll"⟩
#guard ubWith "br on poison" deadOnUnwind.ub
#guard verdict deadOnUnwind.ok == .ret 5
#guard verdict (without deadOnUnwind.ub "dead_on_unwind ") == .ret 5

/-- `dead_on_return`: the callee writes through the parameter and returns, so the object is poison
afterwards; the control's `dead_on_return(4)` leaves the second field alone. -/
def deadOnReturn : Pair := ⟨include_str "dead_on_return.ub.ll", include_str "dead_on_return.ok.ll"⟩
#guard ubWith "br on poison" deadOnReturn.ub
#guard verdict deadOnReturn.ok == .ret 9
#guard verdict (without deadOnReturn.ub "dead_on_return ") == .ret 1

/-! ### Only the bytes written through the parameter die

LangRef: "the behavior is as-if any memory written through the pointer during the execution of the
function is overwritten with a poison value upon function return" (`LangRef c46feed:1929-1934`);
"This includes memory written by the implicit write implied by the `writable` attribute" (`:1913-1915`).
LLVM 23.1.6's DSE treats such an argument as an `alloca`, bounded by the byte count
(`DeadStoreElimination.cpp:1210-1225`). Each program below: `main` stores 9 into both `i32`s of
`%o`, calls `@f` (whose body is `body`, its parameter `%p` with attributes `attr`), then branches
on the `i32` at byte `off` of `%o`: `ret 9` if it is still 9, `ret 0` if not, UB on poison. -/

/-- The program described above (`ret 9` when the byte at `off` keeps its 9). -/
def deadSrc (attr body : String) (off : Nat) (site : String := "") (extra : String := "") :
    String :=
  s!"{extra}define void @f(ptr {attr} %p) \{\n{body}  ret void\n}\n" ++
  "define i32 @main() {\n  %o = alloca [2 x i32], align 4\n  store i32 9, ptr %o, align 4\n" ++
  "  %o4 = getelementptr inbounds i8, ptr %o, i64 4\n  store i32 9, ptr %o4, align 4\n" ++
  s!"  call void @f(ptr {site}%o)\n  %r = getelementptr inbounds i8, ptr %o, i64 {off}\n" ++
  "  %v = load i32, ptr %r, align 4\n  %c = icmp eq i32 %v, 9\n  br i1 %c, label %y, label %n\n" ++
  "y:\n  ret i32 9\nn:\n  ret i32 0\n}\n"

/-- A store of 0 through `%p` at byte `off`. -/
def storeAt (off : Nat) : String :=
  s!"  %q = getelementptr inbounds i8, ptr %p, i64 {off}\n  store i32 0, ptr %q, align 4\n"

-- The callee writes nothing through the parameter: nothing dies (was the deviation M15, pinned
-- in `OverApprox.lean` as UB).
#guard verdict (deadSrc "dead_on_return" "" 0) == .ret 9
-- A store through a pointer derived from the parameter (`getelementptr`): those bytes die, the
-- others keep their value.
#guard ubWith "br on poison" (deadSrc "dead_on_return" (storeAt 4) 4)
#guard verdict (deadSrc "dead_on_return" (storeAt 4) 0) == .ret 9
-- A copy of the pointer stored and reloaded is still based on it (its roots ride in memory).
#guard ubWith "br on poison" (deadSrc "dead_on_return"
  "  %s = alloca ptr, align 8\n  store ptr %p, ptr %s, align 8\n  %l = load ptr, ptr %s, align 8\n  store i32 0, ptr %l, align 4\n" 0)
-- A callee's store through the pointer happens during the call.
#guard ubWith "br on poison" (deadSrc "dead_on_return" "  call void @g(ptr %p)\n" 0 ""
  "define void @g(ptr %q) {\n  store i32 0, ptr %q, align 4\n  ret void\n}\n")
-- `dead_on_return(4)`: a store beyond the 4 bytes keeps its value (0, not 9, and no poison).
#guard verdict (deadSrc "dead_on_return(4)" (storeAt 4) 4) == .ret 0
#guard ubWith "br on poison" (deadSrc "dead_on_return(4)" (storeAt 0) 0)
-- `writable dereferenceable(8)`: the store-back at entry writes through the pointer, so all eight
-- bytes die though the body writes none.
#guard ubWith "br on poison" (deadSrc "dead_on_return writable dereferenceable(8)" "" 4)
#guard verdict (deadSrc "dead_on_return writable dereferenceable(4)" "" 4) == .ret 9
-- A call-site `dead_on_return` the callee's parameter does not carry, beyond the call site's
-- `writable` range: the bytes written through the argument are not recorded, `unsupported`.
#guard unsupportedHas "call-site dead_on_return" (deadSrc "" (storeAt 0) 0 "dead_on_return ")
-- The same with the callee's own attribute: the callee's exit poisons what it wrote.
#guard ubWith "br on poison" (deadSrc "dead_on_return" (storeAt 0) 0 "dead_on_return ")

/-- `main` stores 1 into `%a`, passes it to the external `@ext` (its parameter `dead_on_return` with
`attr`, the declaration's function attributes `fattr`), then branches on it: `ret 1` if it is still
1. The environment frame poisons the whole extent where a legal environment may write through the
pointer (`ParamAttrs.envDead`); where it may not, it writes no byte through it, so nothing dies. -/
def extDeadSrc (attr fattr : String) : String :=
  s!"declare void @ext(ptr dead_on_return{attr}){fattr}\n" ++
  "define i32 @main() {\n  %a = alloca i32, align 4\n  store i32 1, ptr %a, align 4\n" ++
  "  call void @ext(ptr %a)\n  %v = load i32, ptr %a, align 4\n  %c = icmp eq i32 %v, 1\n" ++
  "  br i1 %c, label %t, label %e\nt:\n  ret i32 1\ne:\n  ret i32 2\n}\n"

#guard ubWith "br on poison" (extDeadSrc "" "")
#guard verdict (extDeadSrc " readonly" "") == .ret 1
#guard verdict (extDeadSrc "" " memory(argmem: read)") == .ret 1
#guard verdict (extDeadSrc "" " memory(none)") == .ret 1

/-- `initializes` on a declaration (`poisonInitializes`): the environment leaves the bytes it
does not write poison; the control drops the attribute. llubi rejects the unknown call. -/
def initializesDecl : Pair :=
  ⟨include_str "initializes_decl.ub.ll", include_str "initializes_decl.ok.ll"⟩
#guard ubWith "br on poison" initializesDecl.ub
#guard verdict initializesDecl.ok == .ret 1

end LLVM2Lean.Tests.IR.Sem.Pairs.Attrs
