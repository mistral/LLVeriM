import LLVM2Lean.Tests.IR.Sem.Pairs.Run
import LLVM2Lean.Tests.IR.Sem.Pairs.Memory

/-!
# A call's refusals come after the UB the standard decides on the same step

The check order (docs: semantics, "Refusals come after decided UB"): a step answers `unsupported`
only after every check of the same step whose UB LangRef decides. On a call (`beginCall`,
`evalCallArgs`):

* an argument's refusal (an attribute not modelled, a pointer without provenance asked for bytes, a
  `byval` without `align`, a call-site `byval readnone`, a `byval` copy only the caller's rights
  forbid reading) waits for the later arguments' checks and the store-backs' write checks;
* an ABI difference that changes no argument pass (`zeroext`, …) waits for them too, and so does a
  `byval` at another `align` than the callee's, after the call site's own `align` and the copy's
  read; one that changes what the passes read (`byval` on one side or at another size, `sret`) is
  refused before them;
* a `writable` argument of an intrinsic call is refused after the intrinsic's own run, its
  store-back written first as for any call (poison where it read poison);
* a `cmpxchg` of unmarked `initializes` bytes is refused after the access's own UB (`Inst.exec`).

Each UB guard fails if its refusal is moved back before the check; each control pins the refusal.
-/

namespace LLVM2Lean.Tests.IR.Sem.Pairs.CallOrder

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.Pairs

/-- The run is UB, whatever the message. -/
def isUb (src : String) : Bool := verdict src matches .ub _

/-! ## An argument's refusal waits for the later arguments' checks -/

/-- A call-site `readonly` (not modelled) on argument 0; argument 1 is `noundef {x}`. -/
def uncheckedArg (x : String) : String := s!"
define i32 @g(ptr %p, i32 %x) \{
  ret i32 3
}
define i32 @main() \{
  %a = alloca i32, align 4
  %r = call i32 @g(ptr readonly %a, i32 noundef {x})
  ret i32 %r
}"

#guard ubWith "argument 1 violates noundef" (uncheckedArg "poison")
#guard Memory.unsuppWith "argument 0: attribute readonly/writeonly/readnone not modelled"
  (uncheckedArg "1")

/-- Argument 0 a pointer without provenance under `dereferenceable(4)`; argument 1 `noundef {x}`. -/
def noprovArg (x : String) : String := s!"
define i32 @g(ptr dereferenceable(4) %p, i32 %x) \{
  ret i32 3
}
define i32 @main() \{
  %q = inttoptr i64 4096 to ptr
  %r = call i32 @g(ptr %q, i32 noundef {x})
  ret i32 %r
}"

#guard ubWith "argument 1 violates noundef" (noprovArg "poison")
#guard Memory.unsuppWith "argument 0: dereferenceable(4) on a pointer without provenance"
  (noprovArg "1")

/-- A `byval(i32)` without `align` on both sides, of the `{src}` block; argument 1 `noundef {x}`. -/
def byvalNoAlign (src x : String) : String := s!"
define i32 @g(ptr byval(i32) %p, i32 %x) \{
  ret i32 3
}
define i32 @main() \{
  %a = alloca i32, align 4
  %b = alloca i8, align 1
  store i32 5, ptr %a, align 4
  %r = call i32 @g(ptr byval(i32) {src}, i32 noundef {x})
  ret i32 %r
}"

#guard ubWith "argument 1 violates noundef" (byvalNoAlign "%a" "poison")
#guard Memory.unsuppWith "argument 0: byval without align" (byvalNoAlign "%a" "1")
-- A 1-byte source is out of bounds for the 4-byte copy (the bytes `byval` makes dereferenceable):
-- UB whatever the target's alignment, before the refusal.
#guard ubWith "out-of-bounds" (byvalNoAlign "%b" "1")

/-- A call-site `readnone` on a `byval` argument (not checked); argument 1 `noundef {x}`. -/
def byvalReadnoneSite (x : String) : String := s!"
define i32 @g(ptr byval(i32) align 4 %p, i32 %x) \{
  ret i32 3
}
define i32 @main() \{
  %a = alloca i32, align 4
  store i32 5, ptr %a, align 4
  %r = call i32 @g(ptr byval(i32) align 4 readnone %a, i32 noundef {x})
  ret i32 %r
}"

#guard ubWith "argument 1 violates noundef" (byvalReadnoneSite "poison")
#guard Memory.unsuppWith "argument 0: a call-site readnone on a byval argument"
  (byvalReadnoneSite "1")

/-- `@mid`, `memory(none)`, copies `@gl` by value (a read only its `memory(none)` forbids);
argument 1 `noundef {x}`. -/
def byvalForbidArg (x : String) : String := s!"
@gl = global i32 5
define i32 @callee(ptr byval(i32) align 4 %p, i32 %x) \{
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define i32 @mid() memory(none) \{
  %r = call i32 @callee(ptr byval(i32) align 4 @gl, i32 noundef {x})
  ret i32 %r
}
define i32 @main() \{
  %r = call i32 @mid()
  ret i32 %r
}"

#guard ubWith "argument 1 violates noundef" (byvalForbidArg "poison")
#guard Memory.unsuppWith "argument 0: a byval copy of memory that the caller's memory(...)"
  (byvalForbidArg "1")

/-- Argument 0 refused (a pointer without provenance asked for bytes), argument 1 a `writable`
store-back through `@k`'s `{attr}` parameter. -/
def refusedThenStoreBack (attr : String) : String := s!"
define void @g(ptr %p, ptr %q) \{
  ret void
}
define void @k(ptr {attr} %q) \{
  %n = inttoptr i64 4096 to ptr
  call void @g(ptr dereferenceable(4) %n, ptr writable dereferenceable(4) %q)
  ret void
}
define i32 @main() \{
  %x = alloca i32, align 4
  call void @k(ptr %x)
  ret i32 0
}"

-- The store-back is a write through a `readonly` parameter, UB before the argument's refusal.
#guard isUb (refusedThenStoreBack "readonly")
#guard Memory.unsuppWith "argument 0: dereferenceable(4) on a pointer without provenance"
  (refusedThenStoreBack "noundef")

/-! ## ABI attributes that differ: after the arguments, unless the passes depend on them -/

/-- `@g`'s parameter 0 is `zeroext`, the call site's is not; argument 1 `noundef {x}`. -/
def abiFlag (x : String) : String := s!"
define i32 @g(i32 zeroext %y, i32 %x) \{
  ret i32 3
}
define i32 @main() \{
  %r = call i32 @g(i32 1, i32 noundef {x})
  ret i32 %r
}"

-- "otherwise the behavior may be undefined" (LangRef c46feed:1323-1325): `unsupported`, after the
-- arguments' decided UB.
#guard ubWith "argument 1 violates noundef" (abiFlag "poison")
#guard Memory.unsuppWith "ABI attributes differ between the call site and the callee (argument 0"
  (abiFlag "1")

/-- `@h`'s result is `zeroext`, the call site's is not; its argument is `noundef {x}`. -/
def abiRet (x : String) : String := s!"
define zeroext i8 @h(i32 %x) \{
  ret i8 3
}
define i32 @main() \{
  %r = call i8 @h(i32 noundef {x})
  ret i32 0
}"

#guard ubWith "argument 0 violates noundef" (abiRet "poison")
#guard Memory.unsuppWith "ABI attributes differ between the call site and the callee (call result"
  (abiRet "1")

/-- `@g`'s `byval` is `i64`, the call site's `i32`: the copy's size depends on the side. -/
def abiByvalSize (x : String) : String := s!"
define i32 @g(ptr byval(i64) align 8 %p, i32 %x) \{
  ret i32 3
}
define i32 @main() \{
  %a = alloca i64, align 8
  %r = call i32 @g(ptr byval(i32) align 8 %a, i32 noundef {x})
  ret i32 %r
}"

-- The argument passes cannot run without choosing a side: refused before them (a later argument's
-- UB is not judged).
#guard Memory.unsuppWith "byval on one side of the call only, or at types of different sizes"
  (abiByvalSize "poison")

/-- `@g`'s `byval(i32)` parameter is `align {calleeAl}`, the call site's `align {siteAl}`, on the
`{src}` block; argument 1 `noundef {x}`. -/
def byvalAlignDiff (calleeAl siteAl src x : String) : String := s!"
define i32 @g(ptr byval(i32) align {calleeAl} %p, i32 %x) \{
  ret i32 3
}
define i32 @main() \{
  %a = alloca i32, align 4
  %b = alloca i8, align 16
  %c = alloca i32, align 16
  store i32 5, ptr %a, align 4
  store i32 5, ptr %c, align 16
  %r = call i32 @g(ptr byval(i32) align {siteAl} {src}, i32 noundef {x})
  ret i32 %r
}"

-- The copy is made under either reading of the difference, a `memcpy` from the source (LangRef
-- c46feed:1373-1376): it reads a 4-aligned source at the call site's own `align 16`, misaligned
-- under some layout, UB before the refusal (`byval_misalign_callsite` of the corpus). The `align 16`
-- itself is decided on the run's address (docs: readings of LangRef, "Alignment decided on the
-- run's address"), here 16-aligned: no poison.
#guard ubWith "misaligned access" (byvalAlignDiff "4" "16" "%a" "1")
-- A 16-aligned 1-byte source is out of bounds for the 4-byte copy: UB before the refusal.
#guard ubWith "out-of-bounds" (byvalAlignDiff "4" "16" "%b" "1")
-- A later argument's UB comes first too.
#guard ubWith "argument 1 violates noundef" (byvalAlignDiff "4" "16" "%c" "poison")
#guard Memory.unsuppWith "byval with different alignments on the two sides of the call"
  (byvalAlignDiff "4" "16" "%c" "1")
-- The callee's `align 16` is not the call site's claim (an ABI or an optimisation attribute,
-- LangRef does not say): a 4-aligned source is refused, not UB (`byval_misalign` of the corpus).
#guard Memory.unsuppWith "byval with different alignments on the two sides of the call"
  (byvalAlignDiff "16" "4" "%a" "1")

/-! ## A `writable` argument of an intrinsic call: refused after the intrinsic's run -/

/-- A `memset` of `{n}` bytes through a `writable dereferenceable(4)` 4-byte `alloca`, in `@k`
whose parameter is `{attr}`. -/
def writableMemset (attr n : String) : String := s!"
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
define void @k(ptr {attr} %q) \{
  call void @llvm.memset.p0.i64(ptr writable dereferenceable(4) %q, i8 0, i64 {n}, i1 false)
  ret void
}
define i32 @main() \{
  %x = alloca i32, align 4
  call void @k(ptr %x)
  ret i32 0
}"

-- The store-back writes back what it read, so the `memset` runs: its out-of-bounds write is UB
-- before the refusal.
#guard isUb (writableMemset "noundef" "8")
#guard Memory.unsuppWith "call-site writable or byval on an intrinsic call"
  (writableMemset "noundef" "4")
-- Under a `writeonly` parameter the store-back writes back poison ("reading the location prior to
-- writing it results in a poison value", LangRef c46feed:2339-2340), written as for any call: the
-- `memset` runs on that memory, and its out-of-bounds write is UB before the refusal.
#guard isUb (writableMemset "writeonly" "8")
#guard Memory.unsuppWith "call-site writable or byval on an intrinsic call"
  (writableMemset "writeonly" "4")

/-- `llvm.load.relative` through a `writable dereferenceable(4)` `alloca` holding `0`, in `@k` whose
parameter is `{attr}`; the call's result is `{res}`. -/
def writableLoadRel (attr res : String) : String := s!"
declare ptr @llvm.load.relative.i64(ptr, i64)
define void @k(ptr {attr} %q) \{
  %r = call {res} ptr @llvm.load.relative.i64(ptr writable dereferenceable(4) %q, i64 0)
  ret void
}
define i32 @main() \{
  %x = alloca i32, align 4
  store i32 0, ptr %x, align 4
  call void @k(ptr %x)
  ret i32 0
}"

-- The intrinsic reads what the store-back wrote: under `writeonly`, a poison entry, so a poison
-- result, which the call's `noundef` makes UB before the refusal.
#guard ubWith "noundef" (writableLoadRel "writeonly" "noundef")
#guard Memory.unsuppWith "call-site writable or byval on an intrinsic call"
  (writableLoadRel "writeonly" "")
-- Without `writeonly` the store-back writes back the `0` it read: the entry's result has the
-- table's provenance (the intrinsic's own refusal).
#guard Memory.unsuppWith "llvm.load.relative of a pointer with provenance"
  (writableLoadRel "noundef" "noundef")

/-! ## A `cmpxchg` of unmarked `initializes` bytes: after the access's own UB -/

/-- A `cmpxchg` at byte offset `{off}` of an `initializes((0, 8))` parameter's unmarked bytes. -/
def casInits (off : String) : String := s!"
define i32 @cas(ptr initializes((0, 8)) %p) \{
  %q = getelementptr i8, ptr %p, i64 {off}
  %r = cmpxchg ptr %q, i32 0, i32 1 seq_cst seq_cst
  store i64 1, ptr %p, align 8
  ret i32 0
}
define i32 @main() \{
  %a = alloca i64, align 8
  %r = call i32 @cas(ptr %a)
  ret i32 %r
}"

-- Misaligned (LangRef: an overestimated alignment is UB): UB before the refusal.
#guard isUb (casInits "1")
#guard Memory.unsuppWith "cmpxchg of bytes it reads as poison" (casInits "0")

end LLVM2Lean.Tests.IR.Sem.Pairs.CallOrder
