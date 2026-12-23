import LLVM2Lean.Tests.IR.Sem.Pairs.Run

/-!
# Readings LLVM's code settles: code by address, a label address's bits

Each case is one of the ledger's (`corpus/llvm-readings/README.md`), with LLVM 23.1.6's llubi
result, and a control that flips when the reading is taken away.

* R38, a label address's bits (`c88`): LangRef lists a label address's defined uses, and inspecting
  its bits is not one (`LangRef c46feed:5620-5627`), so it is UB; the semantics does not follow the
  bits to what inspects them, so `ptrtoint` and `ptrtoaddr` of a label address are `unsupported`
  (llubi runs `c88` to 10). A label address passed around unconverted stays defined, and
  `indirectbr` takes a pointer without provenance to the label at its address (llubi:
  `tools/llubi/lib/Context.cpp:1142-1150`; docs: readings of LangRef, "Inspecting a label
  address").
* R13, a call through a pointer that designates no function (`c86`): llubi resolves a callee by
  its address alone and reports any other as UB (`tools/llubi/lib/Context.cpp:1133-1141`,
  `Interpreter.cpp:2063-2067`); no pass acts. A call into a block of the module that is not code is
  UB; one at an address no block of the module holds stays `unsupported`, since the environment
  may have code there (docs: readings of LangRef, "Calls through a null pointer").
-/

namespace LLVM2Lean.Tests.IR.Sem.CodeAddr

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.Pairs

/-! ## R38: a label address's bits -/

/-- `c88`: a label address's `ptrtoint` stored and loaded back, its low bits in the result, its
`ptrtoaddr` compared with a global's, the integer turned back into a pointer for `indirectbr`.
llubi: exit 10; LangRef makes it UB (`%lo` reaches the exit code, `%e` compares the label's
address), and the conversion is `unsupported` here. `delta` is added to the integer before the
`inttoptr`. -/
def c88 (delta : String := "0") : String := s!"
@g = global i32 0
@sink = global i64 0
define i32 @main() \{
entry:
  %i = ptrtoint ptr blockaddress(@main, %bb) to i64
  store i64 %i, ptr @sink, align 8
  %j = load i64, ptr @sink, align 8
  %lo = and i64 %j, 7
  %ba = ptrtoaddr ptr blockaddress(@main, %bb) to i64
  %ga = ptrtoaddr ptr @g to i64
  %e = icmp eq i64 %ba, %ga
  %ez = zext i1 %e to i64
  %x = add i64 %lo, %ez
  %jd = add i64 %j, {delta}
  %t = inttoptr i64 %jd to ptr
  indirectbr ptr %t, [label %bb]
bb:
  %r = trunc i64 %x to i32
  %r10 = add i32 %r, 10
  ret i32 %r10
}"

#guard match verdict (c88) with
  | .unsupported m => m.startsWith "ptrtoint/ptrtoaddr of a label address"
  | _ => false

/-- A label address passed around without converting its bits, through memory: defined. -/
def c88pass : String := "
define i32 @main() {
entry:
  %s = alloca ptr, align 8
  store ptr blockaddress(@main, %bb), ptr %s, align 8
  %t = load ptr, ptr %s, align 8
  indirectbr ptr %t, [label %bb]
bb:
  ret i32 10
}"

#guard verdict c88pass == .ret 10
-- Control: `indirectbr` through an address no label has.
#guard ubWith "indirectbr on a pointer without provenance at no block address" "
define i32 @main() {
entry:
  %t = inttoptr i64 12345 to ptr
  indirectbr ptr %t, [label %bb]
bb:
  ret i32 10
}"

/-- A pointer computed from a label address by `getelementptr` compared with a global's address: UB
as the label address is (`labelCmpUB`; LangRef c46feed:5620-5627, step 1), although llubi exits 0
for the comparison when run. `lhs` is the pointer compared. -/
def gepCmp (lhs : String) : String := s!"
@g = global i32 0
define i32 @main() \{
entry:
  %p = getelementptr i8, ptr blockaddress(@main, %bb), i64 1
  %c = icmp eq ptr {lhs}, @g
  %z = zext i1 %c to i32
  indirectbr ptr blockaddress(@main, %bb), [label %bb]
bb:
  ret i32 %z
}"

#guard ubWith "icmp of a label address (blockaddress) with a pointer other than null" (gepCmp "%p")
-- The label address itself, the same.
#guard ubWith "icmp of a label address (blockaddress) with a pointer other than null"
  (gepCmp "blockaddress(@main, %bb)")

/-! ## R13: a call through a pointer that designates no function -/

/-- `c86`: calls through a global variable, the caller's `alloca` and `inttoptr` of 4096, one path
each, chosen by `@sel` (`sel`; another value takes none). llubi on `sel = 0`: UB ("Indirect call
through invalid function pointer"). -/
def c86 (sel : Nat) : String := s!"
@sel = global i32 {sel}
@gv = global i32 0
define i32 @main() \{
entry:
  %a = alloca i32, align 4
  %s = load i32, ptr @sel, align 4
  switch i32 %s, label %done [ i32 0, label %cg
                               i32 1, label %ca
                               i32 2, label %ci ]
cg:
  call void @gv()
  br label %done
ca:
  call void %a()
  br label %done
ci:
  call void inttoptr (i64 4096 to ptr)()
  br label %done
done:
  %r = phi i32 [ 1, %cg ], [ 2, %ca ], [ 3, %ci ], [ 0, %entry ]
  ret i32 %r
}"

#guard ubWith "call through a pointer into a block that is not code" (c86 0)
#guard ubWith "call through a pointer into a block that is not code" (c86 1)
-- No block of the module holds 4096: the environment may have code there.
#guard verdict (c86 2) == .unsupported "call through a pointer without provenance at an address no \
  block of the module holds (the environment may have code there)"
-- Control: no call.
#guard verdict (c86 3) == .ret 0

/-- A call through `inttoptr` of the address of `target` (`ptrtoaddr`, which exposes nothing), at
offset `off`. -/
def callAddr (target : String) (off : String := "0") : String := s!"
@gv = global [4 x i32] zeroinitializer
define i32 @f() \{
  ret i32 7
}
define i32 @main() \{
  %i = ptrtoaddr ptr {target} to i64
  %j = add i64 %i, {off}
  %p = inttoptr i64 %j to ptr
  %r = call i32 %p()
  ret i32 %r
}"

-- At a function's address: llubi calls it, whatever the provenance.
#guard verdict (callAddr "@f") == .ret 7
-- Inside a global variable, at its start and past it: UB (llubi: an invalid function pointer).
#guard ubWith "call through a pointer without provenance into a block that is not code"
  (callAddr "@gv")
#guard ubWith "call through a pointer without provenance into a block that is not code"
  (callAddr "@gv" "4")
-- Control: past the function's address, which no block of the module holds.
#guard verdict (callAddr "@f" "1") == .unsupported "call through a pointer without provenance at \
  an address no block of the module holds (the environment may have code there)"

/-- A call through a pointer into `@gv` at offset `off`, with its provenance. -/
def callGep (off : String) : String := s!"
@gv = global [4 x i32] zeroinitializer
define i32 @main() \{
  %p = getelementptr i8, ptr @gv, i64 {off}
  call void %p()
  ret i32 0
}"

#guard ubWith "call through a pointer into a block that is not code" (callGep "12")
-- Outside the block, its address may be a function's (llubi would then call it).
#guard verdict (callGep "16") ==
  .unsupported "call through a pointer outside its block, whose address may be a function's"

end LLVM2Lean.Tests.IR.Sem.CodeAddr
