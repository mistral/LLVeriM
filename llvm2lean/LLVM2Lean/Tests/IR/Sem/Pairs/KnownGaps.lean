import LLVM2Lean.Tests.IR.Sem.Pairs.Run

/-!
# UB/control pairs: known gaps that remove UB (docs: limits, "Known gaps pinned by tests")

Where LangRef states a rule the semantics does not check, and the row stays open. Each pair's
first side (`ub`) breaks the rule and is **pinned to the semantics' current verdict, a defined
one**, with a comment `known gap: <row>` naming its row of the table below by its opening words;
its control is defined for both. A fix that closes a row gives the first side the verdict the rule
of readings gives (docs: readings of LangRef, "How a reading is chosen"), so the pin fails and must be
flipped: to `ubWith` where the breach is UB (LangRef says so, or LLVM's optimiser acts on it), as
the pairs of `Attrs.lean` are; to `unsupported` where a run cannot tell whether the rule is broken
(the rule's step 3), as for the address-capture rows. llubi checks none of these rules, so the differential corpus cannot
see them either.

llubi is llubi 23.1.3 through `scripts/difftest/oracle.py` (`--deterministic`).

| known gap | pair | llubi | ours | LangRef c46feed |
|---|---|---|---|---|
| alias metadata and access groups are dropped (`!tbaa`) | `known_tbaa` | ret 2 / ret 2 | ret 2 / ret 2 | :7598-7600 |
| alias metadata and access groups are dropped (`!alias.scope`, `!noalias`) | `known_alias_scope` | ret 2 / ret 2 | ret 2 / ret 2 | :7712-7720 |
| alias metadata and access groups are dropped (`llvm.loop.parallel_accesses`) | `known_parallel_accesses` | ret 3 / ret 3 | ret 3 / ret 3 | :8716-8721 |
| an access of no byte in a `memory(none)` function is UB; exact: defined (it reads and writes nothing, so no pass can act; llubi models no `memory(...)`) | `zeroMemNone` (inline) | not run | UB / ret 0 | :2309 (no rule at zero bytes) |
| the old value of `atomicrmw` and `cmpxchg` on an integer, and the C-string reads of `puts`, `printf`'s `%s` and `__assert_fail`, read the bytes of a pointer `captures` keeps private without the integer load's check (`strlen` and the string readers make it, `Libc.barCheck`) | `rmwCapture`, `cmpxchgCapture` (inline) | not run | ret 1 / ret 1 | :3956-3957, :12485-12486 |
| a copy a `captures(none)` callee stores where it outlives the call carries the address out: the caller's comparison of the copy with its `alloca` after the return is answered `unsupported` (`StG.cmpEnded`); exact: UB, which needs the call's clause recorded in the root | `globCapture` (inline) | not run | unsupported / ret 1 | :1566, :3930-3936, :3956-3957 |

The UB sides' C-level and LangRef reasons are in the `.ll` files' comments.

An additional inline pair, `addressCapture`, pins the address-capture dimension on definitions:
`ptrtoaddr` leaks a `captures(none)` argument's address through a global. A run cannot tell
whether the function's behaviour depends on the address (`capBreach`), so the leaking side is
`unsupported` at the conversion
(`StG.addrCaptureBarred`, docs: pointers, "Capture") and the control returns 1; it is not part of
the llubi run recorded above. A comparison that reads the address is `unsupported` too
(`StG.cmpCaptureBarred`; its cases are in `Capture.lean`). The inline pair `intLoadCapture` pins
the route closed in 0.3.0: the pointer's bytes loaded as an integer, refused as the conversion is
(`capBreach`). A parameter passed null, or an address without provenance, keeps nothing private:
no block's placement can change what the call does (`Capture.lean`, `nullArgSrc`).

**Pinned elsewhere.** `noalias` on definitions with `SemCfg.noaliasExact` off: the UB side of the
`noalias` pair returns 1 at `SemCfg.relaxed` (`Attrs.lean`,
`#guard verdict noalias.ub SemCfg.relaxed == .ret 1`), which
is this file's kind of pin; it is not repeated here.

**Not pinned.**
* A global declaration used beyond the size of the definition it links to
  (`LangRef c46feed:901-905`; docs: modules and global values, "Link-level assumptions"): the UB is
  relative to another module's definition. One module holds either the declaration, whose declared
  size is the only size in sight (an access within it is defined, and no fix of the row would make
  it UB), or the definition, never both with different sizes.
* The environment rows: the environment's accesses are judged through every pointer it may hold
  (`St.envHeld`), its reads included, and `nosync` is checked.

**Closed, kept as UB/control pairs:** "a pointer the environment produces carries no root"
(`known_env_ptr_root`, LangRef c46feed:1825-1831): such a pointer carries `Root.env` and is judged
through the roots of the pointers the environment holds (`StG.rootSets`), so the UB side is UB
(`readonly`) with the scripted environment; llubi rejects both sides ("unsupp."). "`noalias` on a
return value is dropped" (`known_noalias_ret`, LangRef c46feed:1534-1538): a non-null result is
`unsupported` in the caller (`CalleeLate.why?`); llubi returns 1 on both sides. "The exit writes are
judged only by the activations another thread enters later" (`initRetNoalias`, LangRef
c46feed:1511-1514, :1885-1886): the poison an `initializes` parameter's unmarked bytes get at a
normal return is judged as a store through the argument (`checkFinalize`), so the UB side breaks
`@f`'s `noalias`; its threaded forms are in `Tests/IR/Concurrency/xthread/Pinned.lean`
(`initDuring`, `initUnord`). The `dead_on_*` poison is still judged only by the activations entered
later (`deadGap` there).

**Closed, no longer a gap:** "`norecurse` is checked on the current call stack" (the pair
`known_norecurse_xstack`, LangRef c46feed:2520-2530). A cycle that no stack holds runs defined, and
that is exact. Two activations at once on two threads close no cycle of the dynamic call graph, but
GlobalOpt localises a global they share, so a read of a global's byte that the reader's activation
wrote first, after another thread's activation of the same function wrote it, is `unsupported` (step
2; ledger R09). A cycle closed over time, by activations that
never overlap, is where LangRef reads two ways ("does not participate in recursion" against a cycle
of call edges); no LLVM 23.1.6 pass can act on it, GlobalOpt localising only a global dead on entry
to each activation, and llubi never names `norecurse`, so it is defined by the structural exception
of step 3 (ledger R65). The pair's program is now the regular test `overTime` in
`LLVM2Lean/Tests/IR/Sem/Pending.lean` (`c80`'s program, with a global GlobalOpt localises to no
effect), beside `nestedInferred` (`c79`, a cycle through a callback, UB); the two threads are
`LLVM2Lean/Tests/IR/Sem/NorecurseThreads.lean`.
-/

namespace LLVM2Lean.Tests.IR.Sem.Pairs.KnownGaps

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.Pairs

/-! ## `noalias` on a return value -/

/-- `define noalias ptr @f()` returns `@g`, which its caller then reads; the control drops
`noalias`. LangRef gives the claim no consequence (`LangRef c46feed:1535-1538`); LLVM reads the
result as a new object and forwards past the store (`corpus/llvm-readings/c03-noalias-result.ll`).
A non-null result is `unsupported`, in the caller after its checks of the result (`CalleeLate`;
docs: readings of LangRef, "noalias results into storage the caller knows"). -/
def noaliasRet : Pair :=
  ⟨include_str "known_noalias_ret.ub.ll", include_str "known_noalias_ret.ok.ll"⟩
#guard match verdict noaliasRet.ub with
  | .unsupported what => hasSub what "noalias on a defined function's result: a non-null result"
  | _ => false
#guard match verdict noaliasRet.ub { noaliasExact := true } with
  | .unsupported what => hasSub what "noalias on a defined function's result: a non-null result"
  | _ => false
#guard verdict noaliasRet.ok == .ret 1

/-! ## Address capture on definitions -/

/-- `ptrtoaddr` exposes the whole address through a global under `captures(none)`. No pointer is
kept or dereferenced after the call, so provenance checks do not detect this address capture.
The control removes the capture restriction. -/
def addressCapture : Pair :=
  let src := "
@observed = global i64 0
define void @leak(ptr captures(none) %p) {
  %a = ptrtoaddr ptr %p to i64
  store i64 %a, ptr @observed
  ret void
}
define i32 @main() {
  %p = alloca i32
  call void @leak(ptr %p)
  %a = load i64, ptr @observed
  %nonzero = icmp ne i64 %a, 0
  %r = zext i1 %nonzero to i32
  ret i32 %r
}"
  ⟨src, without src "captures(none) "⟩

-- Closed: the address capture under `captures(none)` is `unsupported`, the control is defined.
#guard (match verdict addressCapture.ub with
  | .unsupported why => hasSub why "made an integer while the call runs"
  | _ => false)
#guard verdict addressCapture.ok == .ret 1
-- `captures(address)` allows it; so does `captures(address_is_null)`, which keeps nothing private
-- (`CaptureAddress.barsRead`: no pass of LLVM 23.1.6 reads it apart from `address`).
#guard verdict (addressCapture.ub.replace "captures(none)" "captures(address)") == .ret 1
-- Closed: a comparison leaks the address as well (`StG.cmpCaptureBarred`); under
-- `captures(address_is_null)` a comparison with null reads only what the clause allows.
def cmpLeak (clause cmp : String) : String := "@observed = global i64 0
define void @leak(ptr captures(" ++ clause ++ ") %p) {
  %c = icmp " ++ cmp ++ "
  %a = zext i1 %c to i64
  store i64 %a, ptr @observed
  ret void
}
define i32 @main() {
  %p = alloca i32
  call void @leak(ptr %p)
  ret i32 1
}"
#guard (match verdict (cmpLeak "none" "ult ptr %p, @observed") with
  | .unsupported why => hasSub why "a comparison that reads the address"
  | _ => false)
#guard verdict (cmpLeak "address_is_null" "eq ptr %p, null") == .ret 1
#guard verdict (addressCapture.ub.replace "captures(none)" "captures(address_is_null)") == .ret 1
-- Full provenance with restricted address capture: on a definition, refused at the conversion
-- (the parameter now gets a root); on a call site of a definition, refused at the call (its roots
-- come from the definition's own parameters).
#guard (match verdict (addressCapture.ub.replace "captures(none)" "captures(provenance)") with
  | .unsupported why => hasSub why "made an integer while the call runs"
  | _ => false)
#guard (match verdict (addressCapture.ok.replace "call void @leak(ptr %p)"
      "call void @leak(ptr captures(provenance) %p)") with
  | .unsupported why => hasSub why "argument 0: attribute captures (the address"
  | _ => false)
-- A call site's `address_is_null` keeps nothing private, so it is not refused.
#guard verdict (addressCapture.ok.replace "call void @leak(ptr %p)"
  "call void @leak(ptr captures(address_is_null, provenance) %p)") == .ret 1
-- At an external call an address-only restriction constrains nothing a run observes (the
-- environment's answers do not depend on the layout): accepted; a provenance one stays refused.
def extCapture (clause : String) : String := "declare void @ext(ptr)
define i32 @main() {
  %p = alloca i32
  call void @ext(ptr captures(" ++ clause ++ ") %p)
  ret i32 1
}"
#guard verdict (extCapture "provenance") == .ret 1
#guard (match verdict (extCapture "none") with
  | .unsupported why => hasSub why "argument 0: attribute captures not modelled"
  | _ => false)
-- After the call the restriction is over: the caller converts the same pointer, defined.
#guard verdict ("@observed = global i64 0
define void @keep(ptr captures(none) %p) {
  ret void
}
define i32 @main() {
  %p = alloca i32
  call void @keep(ptr %p)
  %a = ptrtoaddr ptr %p to i64
  %nonzero = icmp ne i64 %a, 0
  %r = zext i1 %nonzero to i32
  ret i32 %r
}") == .ret 1

/-- `@leak` stores its `captures(none)` argument into an `alloca` and loads the slot's 8 bytes as an
`i64` while the call runs: the integer is the address (`LangRef c46feed:12485-12486` sends the load
to `bitcast`'s rules, `:13697-13698`), which `@main` then uses. The load reads the address bits of
fragments that the live activation's `captures` keeps private (`Fixed.loadAddrBarred` over the
step's `StG.addrBarSet`), so it is refused as `ptrtoaddr` is (`capBreach`). The control removes the
capture restriction. -/
def intLoadCapture : Pair :=
  let src := "
@observed = global i64 0
define void @leak(ptr captures(none) %p) {
  %slot = alloca ptr
  store ptr %p, ptr %slot
  %a = load i64, ptr %slot
  store i64 %a, ptr @observed
  ret void
}
define i32 @main() {
  %p = alloca i32
  call void @leak(ptr %p)
  %a = load i64, ptr @observed
  %nonzero = icmp ne i64 %a, 0
  %r = zext i1 %nonzero to i32
  ret i32 %r
}"
  ⟨src, without src "captures(none) "⟩

-- Closed: the load reads the address (`Mem.loadUB`, `Fixed.loadAddrBarred`), refused as the
-- conversion is (`capBreach`).
#guard (match verdict intLoadCapture.ub with
  | .unsupported why => hasSub why "integer load of the pointer's bytes"
  | _ => false)
#guard verdict intLoadCapture.ok == .ret 1

/-- `@leak` stores its `captures(none)` argument into an `alloca`, reads the slot's 8 bytes as an
`i64` by `read` while the call runs and publishes them; `@main` compares its `alloca` with a
pointer made from that integer: the caller of `corpus/llvm-readings/c62-capnone-intread-cmp.ll`,
whose result depends on the address only if the callee captured it. InstCombine's `foldAllocaCmp`
counts the call as no capture and folds the comparison to false (`InstCombineCompares.cpp:834-900`
at `llvmorg-23.1.6`); `opt -passes=instcombine` answers `ret i32 0` for both reads below, and keeps
the comparison in the control, which removes the capture restriction. -/
def rmwLeak (read : String) : Pair :=
  let src := "
@observed = global i64 0
define void @leak(ptr captures(none) %p) noinline {
  %slot = alloca ptr
  store ptr %p, ptr %slot
" ++ read ++ "
  store i64 %a, ptr @observed
  ret void
}
define i32 @main() {
  %p = alloca i32
  call void @leak(ptr %p)
  %a = load i64, ptr @observed
  %q = inttoptr i64 %a to ptr
  %c = icmp eq ptr %p, %q
  %r = zext i1 %c to i32
  ret i32 %r
}"
  ⟨src, without src "captures(none) "⟩

/-- `rmwLeak` through `atomicrmw add 0`: the old value is the address, as the plain load's is
(`intLoadCapture`), but the read-modify-write does not make the integer load's check
(`Mem.loadUB`), nor do `cmpxchg` on an integer (`cmpxchgCapture`) and the C-string reads of `puts`,
`printf`'s `%s` and `__assert_fail`; `strlen` and the string readers (`memcmp`, `strchr` …) make it
(`Libc.barCheck`, `Tests/IR/Sem/StrRead.lean`). `llvm.load.relative` is no route: no defined result depends on the bytes it reads of
a kept pointer (`IR/Sem/Intrinsic.lean`). -/
def rmwCapture : Pair := rmwLeak "  %a = atomicrmw add ptr %slot, i64 0 seq_cst"

-- known gap: the old value of `atomicrmw` and `cmpxchg` on an integer (InstCombine folds `@main`'s
-- comparison to 0).
#guard verdict rmwCapture.ub == .ret 1
#guard verdict rmwCapture.ok == .ret 1

/-- `rmwLeak` through `cmpxchg i64` whose old value is the slot's bytes. -/
def cmpxchgCapture : Pair := rmwLeak "  %pr = cmpxchg ptr %slot, i64 0, i64 0 seq_cst seq_cst
  %a = extractvalue {i64, i1} %pr, 0"

-- known gap: the old value of `atomicrmw` and `cmpxchg` on an integer (InstCombine folds `@main`'s
-- comparison to 0).
#guard verdict cmpxchgCapture.ub == .ret 1
#guard verdict cmpxchgCapture.ok == .ret 1

/-- `@st` stores its `captures(none)` argument to a global and returns; `@main` reloads the copy
and compares it with the `alloca` it passed. Storing the pointer is defined by itself, and only an
access through the copy after the return is UB (`LangRef c46feed:3909-3912`, `:3930-3936`), but
the copy carries the address out of the call, which `captures(none)` excludes (`:1566`,
`:3956-3957`): InstCombine's `foldAllocaCmp` counts the call as no capture and folds the
comparison to false (`InstCombineCompares.cpp:834-900` at `llvmorg-23.1.6`; `opt
-passes=instcombine` answers `ret i32 0`, and keeps the comparison in the control). The
clause is no longer known once the call has ended, so the comparison of the copy is refused
(`StG.cmpEnded`), not UB as exact would be. The control removes the capture restriction. -/
def globCapture : Pair :=
  let src := "
@observed = global ptr null
define void @st(ptr captures(none) %p) noinline {
  store ptr %p, ptr @observed
  ret void
}
define i32 @main() {
  %p = alloca i32
  call void @st(ptr %p)
  %q = load ptr, ptr @observed
  %c = icmp eq ptr %p, %q
  %r = zext i1 %c to i32
  ret i32 %r
}"
  ⟨src, without src "captures(none) "⟩

-- known gap: a copy a `captures(none)` callee stores where it outlives the call carries the address
-- out (InstCombine folds `@main`'s comparison to 0): refused, where exact is UB.
#guard match verdict globCapture.ub with | .unsupported _ => true | _ => false
#guard verdict globCapture.ok == .ret 1

/-! ## The exit writes -/

/-- `@f(ptr noalias %p)` stores through `%p`, then calls `@h(ptr @g)`, whose `initializes((0, 4))`
parameter it never stores through: at `@h`'s return LangRef writes undef to `@g`'s four bytes
(`LangRef c46feed:1885-1886`), through a pointer not based on `%p`, during `@f`, to bytes `@f`
modified through `%p`: UB (`:1511-1514`). The control drops `initializes`, so nothing is written. -/
def initRetNoalias : Pair :=
  let src := "
@g = global i32 0
define void @h(ptr initializes((0, 4)) %q) {
  ret void
}
define void @f(ptr noalias %p) {
  store i32 1, ptr %p, align 4
  call void @h(ptr @g)
  ret void
}
define i32 @main() {
  call void @f(ptr @g)
  ret i32 0
}"
  ⟨src, without src " initializes((0, 4))"⟩

-- Closed: the poison is a store through `@g` during `@f`, to bytes `@f` modified through `%p`.
#guard ubWith "noalias: a byte modified"
  initRetNoalias.ub
#guard verdict initRetNoalias.ok == .ret 0

/-! ## An access of no byte under `memory(none)` -/

/-- `@nm`, `memory(none)`, loads and stores `{}` through a global; the control drops the attribute.
Both are defined in the exact semantics: an access of no byte reads and writes nothing, so nothing a
pass assumes from `memory(none)` can be contradicted by it (InstCombine deletes it,
`corpus/llvm-readings/c70-zero-size-kinds.ll`, entry `nomodref`), and llubi models no `memory(...)`.
The effect check judges it as a sized access (`checkEffect`, `StG.noneRead`). The fix (an `n = 0`
case there, or in `accessVerdict`) changes statements users prove against: `Spec/Mem.lean`'s
effect-check lemmas (`checkEffect_run_some`, the `.ub` conclusions of the activation lemmas) gain
`n ≠ 0`, and the policy mirror (`Spec/MemModel/Policy.lean`) follows. -/
def zeroMemNone : Pair :=
  let src := "@g = global i32 0, align 4
define void @nm() noinline memory(none) {
  %v = load {}, ptr @g, align 4
  store {} zeroinitializer, ptr @g, align 4
  ret void
}
define i32 @main() {
  call void @nm()
  ret i32 0
}"
  ⟨src, without src "memory(none) "⟩

-- known gap: the read of no byte is UB under `memory(none)`; exact: defined (`ret 0`).
#guard ubWith "memory(...)" zeroMemNone.ub
#guard verdict zeroMemNone.ok == .ret 0

/-! ## Alias metadata -/

/-- Two stores to one `i32` slot tagged `int` and `long`; the control tags every access `int`. -/
def tbaa : Pair := ⟨include_str "known_tbaa.ub.ll", include_str "known_tbaa.ok.ll"⟩
-- known gap: alias metadata and access groups are dropped (`!tbaa`).
#guard verdict tbaa.ub == .ret 2
#guard verdict tbaa.ok == .ret 2

/-- A store with `!noalias` on the scope of the other accesses, to the same slot; the control puts
every access in the scope. -/
def aliasScope : Pair :=
  ⟨include_str "known_alias_scope.ub.ll", include_str "known_alias_scope.ok.ll"⟩
-- known gap: alias metadata and access groups are dropped (`!alias.scope`, `!noalias`).
#guard verdict aliasScope.ub == .ret 2
#guard verdict aliasScope.ok == .ret 2

/-! ## Parallel loops -/

/-- `a[i + 1] = a[i] + 1` in a loop whose accesses are all in an access group its
`llvm.loop.parallel_accesses` lists; the control drops the metadata. -/
def parallelAccesses : Pair :=
  ⟨include_str "known_parallel_accesses.ub.ll", include_str "known_parallel_accesses.ok.ll"⟩
-- known gap: alias metadata and access groups are dropped (`llvm.loop.parallel_accesses`).
#guard verdict parallelAccesses.ub == .ret 3
#guard verdict parallelAccesses.ok == .ret 3

/-! ## Pointers the environment produces -/

/-- The oracle whose environment answers are `l`, then `0` (`LLVM2Lean/Tests/IR/Sem/Env.lean`'s, whose
docstring explains how to read the list). -/
def envOrc (l : List Nat) : Orc := { Orc.zero with env := fun i => l.getD i 0 }

/-- `@ext`'s first step keeps the 4 bytes of `%a` (answers `0`), then calls back (`5`) the first
exported function, `@put` (`0`), with a pointer into an escaped block (`1`), block 8 (`%a`), at
offset 0 (then the unused address answer and the poison answer, `0`); its second step returns.
The control's `7` shows that the callback writes `%a`. -/
def envPtrOrc : Orc := envOrc [0, 0, 0, 0, 5, 0, 1, 8, 0, 0, 0]

/-- `@f(ptr readonly %p)` hands `%p` to `@ext`, which calls back `@put` with a pointer into `%p`'s
block; `@put` writes through it while `@f` is live: the pointer is based on `%p`, the only pointer
to the block the environment holds, so the write is UB. The control's parameter is not `readonly`.
At the zero oracle `@ext` just returns. -/
def envPtrRoot : Pair :=
  ⟨include_str "known_env_ptr_root.ub.ll", include_str "known_env_ptr_root.ok.ll"⟩
#guard ubWith "readonly: a store through the parameter" envPtrRoot.ub {} envPtrOrc
#guard verdict envPtrRoot.ok {} envPtrOrc == .ret 7
#guard verdict envPtrRoot.ub == .ret 1

end LLVM2Lean.Tests.IR.Sem.Pairs.KnownGaps
