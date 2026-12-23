import LLVM2Lean.Tests.IR.Sem.Pairs.Run

/-!
# UB/control pairs: a deallocation of a pointer equal to null

A `getelementptr` without `inbounds` can move a heap pointer to the address 0 while it keeps its
block. `icmp eq` compares addresses, so the pointer equals null, and `free`, `delete` and `realloc`
take it as null (`Libc.deallocArg`): the free does nothing, `realloc` is `malloc`. What settles it:
for `free`, C17 7.22.3.3p2; for `delete`, llubi, the rule's step 3, since no pass acts
(`tools/llubi/lib/Library.cpp:119-121, 356-359` at `llvmorg-23.1.6`;
`corpus/llvm-readings/c66-delete-addr0.ll`); for `realloc`, C17 7.22.3.5p3, no LLVM code deciding
(`c67-realloc-addr0.ll`). The UB side of each pair frees a pointer one byte into its block instead:
not the start of the block, so UB.
-/

namespace LLVM2Lean.Tests.IR.Sem.Pairs.NullAddr

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.Pairs

/-- `p = malloc(16)`, `z = p + d` by a `getelementptr` without `inbounds` (`d` the text of the
offset, from `%a`, `p`'s address), then `body`, then `free(p)` and `ret %r`. -/
def prog (addr d body : String) : String := s!"declare ptr @malloc(i64)
declare void @free(ptr)
declare ptr @realloc(ptr, i64)
define i32 @main() \{
  %p = call ptr @malloc(i64 16)
  %a = {addr}
  %d = {d}
  %z = getelementptr i8, ptr %p, i64 %d
{body}
  call void @free(ptr %p)
  ret i32 %r
}"

/-- The address of `p` read by `ptrtoint`. -/
def toInt : String := "ptrtoint ptr %p to i64"

/-- The offset that takes `p` to the address 0. -/
def toZero : String := "sub i64 0, %a"
/-- The offset that takes `p` one byte into its block. -/
def toOne : String := "add i64 0, 1"

/-- `free(z)`: nothing at the address 0, UB one byte into the block. -/
def freeBody : String := "  call void @free(ptr %z)
  %r = add i32 0, 0"
def freeZ : Pair := ⟨prog toInt toOne freeBody, prog toInt toZero freeBody⟩
#guard ubWith "free of a pointer that is not the start of its block" freeZ.ub
#guard verdict freeZ.ok == .ret 0

-- The same with the address read by `ptrtoaddr`, which does not make the block escape.
#guard verdict (prog "ptrtoaddr ptr %p to i64" toZero freeBody) == .ret 0

-- `icmp eq z, null` and `free(z)` agree: InstCombine at `minsize` turns `if (z != null) free(z)`
-- into `free(z)` (`tryToMoveFreeBeforeNullTest`), so both forms run alike.
def guarded : String := "  %c = icmp eq ptr %z, null
  br i1 %c, label %done, label %f
f:
  call void @free(ptr %z)
  br label %done
done:
  call void @free(ptr %z)
  %r = zext i1 %c to i32"
#guard verdict (prog toInt toZero guarded) == .ret 1

/-- `realloc(z, 8)` is `malloc(8)`: a fresh block, `p` still alive. UB one byte into the block. -/
def reallocBody : String := "  %n = call ptr @realloc(ptr %z, i64 8)
  store i32 5, ptr %n
  store i32 7, ptr %p
  %r = load i32, ptr %n
  call void @free(ptr %n)"
def reallocZ : Pair := ⟨prog toInt toOne reallocBody, prog toInt toZero reallocBody⟩
#guard ubWith "realloc" reallocZ.ub
#guard verdict reallocZ.ok == .ret 5

-- `realloc(z, 0)` is `realloc(NULL, 0)`, `malloc(0)`: `p` stays alive (its own free comes last).
#guard verdict (prog toInt toZero "  %n = call ptr @realloc(ptr %z, i64 0)
  call void @free(ptr %n)
  store i32 7, ptr %p
  %r = load i32, ptr %p") == .ret 7

-- A free of `z` in a `nofree` function: nothing freed, so `nofree` holds, as for null.
#guard verdict "declare ptr @malloc(i64)
declare void @free(ptr)
define void @g(ptr %z) nofree {
  call void @free(ptr %z)
  ret void
}
define i32 @main() {
  %p = call ptr @malloc(i64 16)
  %a = ptrtoint ptr %p to i64
  %d = sub i64 0, %a
  %z = getelementptr i8, ptr %p, i64 %d
  call void @g(ptr %z)
  call void @free(ptr %p)
  ret i32 0
}" == .ret 0

/-- C++'s `delete` of `z` does nothing ([expr.delete]: deleting a null pointer value has no
effect), as llubi runs it (`delete` is its `free`, a no-op on an address that is null whatever the
provenance, `Library.cpp:119-121, 356-359`; `c66-delete-addr0.ll`); one byte into the block it is
UB. -/
def deleteProg (d : String) : String := s!"declare ptr @_Znwm(i64)
declare void @_ZdlPv(ptr)
define i32 @main() \{
  %p = call ptr @_Znwm(i64 16)
  %a = ptrtoint ptr %p to i64
  %d = {d}
  %z = getelementptr i8, ptr %p, i64 %d
  call void @_ZdlPv(ptr %z)
  call void @_ZdlPv(ptr %p)
  ret i32 0
}"
def deleteZ : Pair := ⟨deleteProg toOne, deleteProg toZero⟩
#guard ubWith "not the start of its block" deleteZ.ub
#guard verdict deleteZ.ok == .ret 0

end LLVM2Lean.Tests.IR.Sem.Pairs.NullAddr
