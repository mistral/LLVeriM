import LLVM2Lean.Tests.IR.Sem.Pairs.Run
import LLVM2Lean.Tests.IR.Sem.Pairs.Memory

/-!
# A call's boundary checks: UB where the standard decides, `unsupported` where it does not

A call's attributes at the boundaries of the semantics (docs: coverage, "Where the semantics answers
unsupported"). Each guard runs a small module's `main` (`verdict`): UB where LangRef decides, by one
text or by composing several (both sides' attributes hold, the implied read of `dereferenceable` is
an access), and `unsupported`, with its reason, where it gives no consequence or the model cannot be
exact. The order guards check that UB the same argument or call decides comes before the refusal; a
later argument's UB comes first too (`CallOrder.lean`).
-/

namespace LLVM2Lean.Tests.IR.Sem.Pairs.CallExact

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.Pairs

/-! ## Both sides' attributes hold, and `noundef` makes their poison UB -/

/-- A callee returning 7 under return attributes `callee`, called with call-site return
attributes `site`. -/
def ret7 (callee site : String) : String := s!"
define {callee} i32 @f() \{
  ret i32 7
}
define i32 @main() \{
  %r = call {site} i32 @f()
  ret i32 0
}"

-- The callee's `noundef`, the call site's `range`, and the reverse: "The intersection of their
-- implied semantics applies" (LangRef c46feed:1325-1326), so the poison meets the `noundef`.
#guard ubWith "call result violates noundef" (ret7 "noundef" "range(i32 0, 1)")
#guard ubWith "violates noundef" (ret7 "range(i32 0, 1)" "noundef")
-- Both on one side: the callee's at its `ret`, the call site's at the call.
#guard ubWith "return value of @f violates noundef" (ret7 "noundef range(i32 0, 1)" "")
#guard ubWith "call result violates noundef" (ret7 "" "noundef range(i32 0, 1)")
-- In range: defined.
#guard verdict (ret7 "noundef" "range(i32 0, 8)") == .ret 0
-- The call's `!range` returns poison (:7852-7854), which the call site's `noundef` makes UB
-- (:1728-1730): UB by composition (an llubi difference: llubi returns poison).
#guard ubWith "call result violates noundef (poison from the call's metadata)"
  ((ret7 "" "noundef").replace "call noundef i32 @f()" "call noundef i32 @f(), !range !0" ++
    "\n!0 = !{i32 0, i32 1}")

/-- A callee whose parameter has attributes `callee`, called on `arg` with call-site attributes
`site`. -/
def argCall (callee site arg : String) : String := s!"
define i32 @g(ptr {callee} %p) \{
  ret i32 3
}
define i32 @main() \{
  %r = call i32 @g(ptr {site} {arg})
  ret i32 %r
}"

#guard ubWith "argument 0 violates noundef" (argCall "noundef" "nonnull" "null")
#guard ubWith "argument 0 violates noundef" (argCall "nonnull" "noundef" "null")
#guard ubWith "argument 0 violates noundef" (argCall "nonnull noundef" "" "null")
-- `dereferenceable(n)` implies `noundef` (:1660-1662): the other side's `nonnull` on null is UB.
#guard ubWith "argument 0 violates" (argCall "nonnull" "dereferenceable(4)" "null")
#guard ubWith "argument 0 violates" (argCall "dereferenceable(4)" "nonnull" "null")
-- No `noundef` at all: the callee receives poison, and does not use it.
#guard verdict (argCall "" "nonnull" "null") == .ret 3

/-- A declaration's `nofpclass(nan) noundef` parameter, called on `x`. -/
def fpDecl (x : String) : String := s!"
declare void @h(double nofpclass(nan) noundef)
define i32 @main() \{
  call void @h(double {x})
  ret i32 0
}"

-- The callee's `nofpclass` is one of its value checks at the call (`ParamAttrs.valueChecks`).
#guard ubWith "argument 0 violates noundef" (fpDecl "0x7FF8000000000000")
#guard verdict (fpDecl "1.0") == .ret 0

/-! ## `dereferenceable`: the implied read is an access -/

/-- `@g` with parameter attributes `attrs`, called on the pointer `%q`, set by `mk`. -/
def derefCall (attrs mk : String) : String := s!"
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @g(ptr {attrs} %p) \{
  ret i32 4
}
define i32 @main() \{
  %a = alloca i32, align 8
{mk}
  %r = call i32 @g(ptr %q)
  ret i32 %r
}"

-- "the implied read of a `dereferenceable` attribute" (:1613-1616) is an access, and "Memory
-- access through a non-dereferenceable pointer is undefined behavior" (:4874-4876).
#guard ubWith "argument 0 violates dereferenceable(8): out-of-bounds access"
  (derefCall "dereferenceable(8)" "  %q = getelementptr i8, ptr %a, i64 0")
#guard verdict (derefCall "dereferenceable(4)" "  %q = getelementptr i8, ptr %a, i64 0") == .ret 4
#guard ubWith "argument 0 violates dereferenceable(4): use after free"
  (derefCall "dereferenceable(4)" "  %q = call ptr @malloc(i64 4)\n  call void @free(ptr %q)")
-- Null: UB (`dereferenceable(n)` implies `nonnull` and `noundef`); allowed by `_or_null`.
#guard ubWith "argument 0 violates dereferenceable(4)"
  (derefCall "dereferenceable(4)" "  %q = getelementptr i8, ptr null, i64 0")
#guard verdict (derefCall "dereferenceable_or_null(4)" "  %q = getelementptr i8, ptr null, i64 0")
  == .ret 4
-- A poison pointer: UB under either.
#guard ubWith "argument 0 violates dereferenceable(4): poison pointer"
  (derefCall "dereferenceable(4)" "  %q = getelementptr inbounds i8, ptr %a, i64 64")
#guard ubWith "argument 0 violates dereferenceable_or_null(4): poison pointer"
  (derefCall "dereferenceable_or_null(4)" "  %q = getelementptr inbounds i8, ptr %a, i64 64")
-- Without provenance: the rule of an access through such a pointer (`Mem.noprovAccess`). A nonzero
-- address is `unsupported`; address 0 and a range that wraps are UB.
#guard Memory.unsuppWith "argument 0: dereferenceable(4) on a pointer without provenance"
  (derefCall "dereferenceable(4)" "  %q = inttoptr i64 4096 to ptr")
#guard ubWith "argument 0 violates dereferenceable(4): null pointer"
  (derefCall "dereferenceable(4)" "  %q = inttoptr i64 0 to ptr")
#guard ubWith "argument 0 violates dereferenceable(4): out-of-bounds access"
  (derefCall "dereferenceable(4)" "  %q = inttoptr i64 -2 to ptr")

/-- `@h` returns `%q`, made in it from its argument `%p`, under the return attribute `attrs`. -/
def derefRet (attrs mk : String) : String := s!"
define {attrs} ptr @h(ptr %p) \{
{mk}
  ret ptr %q
}
define i32 @main() \{
  %a = alloca i32, align 8
  %q = call ptr @h(ptr %a)
  ret i32 4
}"

-- A pointer without provenance that resolves to its contributor (`PPtr.resolveR`): its bytes are
-- checked there, then it is `unsupported`, as an argument and as a return value alike (one rule,
-- `checkDeref` and `checkAttrs`). Exposure resolves it into the `alloca` only where every
-- definition is `optnone` (`StG.exposureStands`): as written the bytes are not checked.
def roundTrip : String := "  %i = ptrtoint ptr %a to i64\n  %q = inttoptr i64 %i to ptr"
#guard Memory.unsuppWith "argument 0: dereferenceable(4) on a pointer without provenance"
  (derefCall "dereferenceable(4)" roundTrip)
#guard Memory.unsuppWith "return value of @h: dereferenceable(4) on a pointer without provenance"
  (derefRet "dereferenceable(4)" (roundTrip.replace "%a" "%p"))
#guard Memory.unsuppWith "return value of @h: dereferenceable(8) on a pointer without provenance"
  (derefRet "dereferenceable(8)" (roundTrip.replace "%a" "%p"))
#guard ubWith "return value of @h violates dereferenceable(8): out-of-bounds access"
  ((derefRet "dereferenceable(8)" (roundTrip.replace "%a" "%p")).replace " {\n"
    " noinline optnone {\n")
#guard verdict (derefRet "dereferenceable(4)" "  %q = getelementptr i8, ptr %p, i64 0") == .ret 4

/-- `@b` with a `byval(i32)` parameter that asks for 8 dereferenceable bytes, on `%q`. -/
def byvalDeref (mk : String) : String := s!"
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @b(ptr byval(i32) align 4 dereferenceable(8) %p) \{
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define i32 @main() \{
  %a = alloca i64, align 8
  store i32 6, ptr %a, align 4
{mk}
  %r = call i32 @b(ptr byval(i32) align 4 dereferenceable(8) %q)
  ret i32 %r
}"

-- Eight bytes at the source: the call passes; the callee's 4-byte copy is not dereferenceable for
-- 8 at its entry (`initFn`'s check of its parameter): UB.
#guard ubWith "parameter violates dereferenceable(8): out-of-bounds access"
  (byvalDeref "  %q = getelementptr i8, ptr %a, i64 0")
-- A freed source: UB at the call.
#guard ubWith "argument 0 violates byval: use after free"
  (byvalDeref "  %q = call ptr @malloc(i64 8)\n  call void @free(ptr %q)")

/-! ## A `byval` copy the caller's rights forbid reading -/

/-- `@mid`, with function attributes `fattrs`, passes `src` by value to `@callee`. -/
def byvalVia (fattrs : String) (src := "@gl") : String := s!"
@gl = global i32 5
define i32 @callee(ptr byval(i32) align 4 %p) \{
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define i32 @mid() {fattrs} \{
  %r = call i32 @callee(ptr byval(i32) align 4 {src})
  ret i32 %r
}
define i32 @main() \{
  %r = call i32 @mid()
  ret i32 %r
}"

-- Under `memory(none)`: whose rights judge the copy LangRef does not say (LLVM infers
-- `memory(none)` for such a caller). `unsupported`.
#guard Memory.unsuppWith "a byval copy of memory that the caller's memory(...) or a readnone"
  (byvalVia "memory(none)")
#guard verdict (byvalVia "") == .ret 5
-- An out-of-bounds source is UB, under `memory(none)` too.
#guard ubWith "out-of-bounds access"
  (byvalVia "memory(none)" "getelementptr (i8, ptr @gl, i64 4)")

/-- The order of the copy's rules: `@mid` is `memory(none)`, and its `byval` source `%q` is based
on `@f`'s `captures(none)` argument after `@f` returned. -/
def byvalCaptNone : String := "
@gp = global ptr null
define i64 @take(ptr byval(i64) align 8 %c) {
  %v = load i64, ptr %c, align 8
  ret i64 %v
}
define void @f(ptr captures(none) %p) {
  store ptr %p, ptr @gp, align 8
  ret void
}
define i64 @mid(ptr %q) memory(none) {
  %r = call i64 @take(ptr byval(i64) align 8 %q)
  ret i64 %r
}
define i32 @main() {
  %a = alloca i64, align 8
  store i64 5, ptr %a, align 8
  call void @f(ptr %a)
  %q = load ptr, ptr @gp, align 8
  %r = call i64 @mid(ptr %q)
  %t = trunc i64 %r to i32
  ret i32 %t
}"

-- The ended `captures(none)` root forbids the read whoever makes it (LangRef c46feed:3909-3911):
-- UB, before the refusal `memory(none)` alone would give.
#guard ubWith "captures: an access through the argument after the call ended" byvalCaptNone
-- Without `captures(none)`, `memory(none)` alone forbids the read: `unsupported`.
#guard Memory.unsuppWith "a byval copy of memory that the caller's memory(...) or a readnone"
  (byvalCaptNone.replace "define void @f(ptr captures(none) %p)" "define void @f(ptr %p)")

/-! ## `norecurse` -/

/-- `@f` (`norecurse`) calls itself once. -/
def norecSelf : String := "
define i32 @f(i32 %n) norecurse {
  %c = icmp eq i32 %n, 0
  br i1 %c, label %done, label %again
again:
  %r = call i32 @f(i32 0)
  ret i32 %r
done:
  ret i32 0
}
define i32 @main() {
  %r = call i32 @f(i32 1)
  ret i32 %r
}"

-- LangRef defines `norecurse` by the dynamic call graph and states no consequence; LLVM 23.1.6
-- localises a `norecurse` function's globals (GlobalOpt): UB, a recorded reading (docs: readings of
-- LangRef, "norecurse cycles on the call stack").
#guard ubWith "norecurse: f is on a cycle of the call graph" norecSelf
-- The call's argument UB precedes it: it is judged in the caller, before the callee is
-- entered. (`initFn`'s own parameter checks come before `enterActive` too, but on a direct call
-- they repeat the call's; only an environment's call into the module could tell them apart.)
#guard ubWith "violates noundef" (norecSelf.replace "@f(i32 0)" "@f(i32 noundef poison)")

end LLVM2Lean.Tests.IR.Sem.Pairs.CallExact
