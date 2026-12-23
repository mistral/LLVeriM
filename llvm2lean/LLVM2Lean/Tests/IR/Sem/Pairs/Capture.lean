import LLVM2Lean.Tests.IR.Sem.Pairs.Run

/-!
# Address capture through comparisons and pointer bits (docs: pointers, "Address capture on definitions")

A parameter's `captures` may keep its address private: `captures(none)` keeps all of it,
`captures(address_is_null)` all but whether it is null (`LangRef c46feed:1550-1551`, `:1569`).
LLVM 23.1.6 acts on a broken `captures(none)` (`corpus/llvm-readings/c62`-`c64`), but whether the
function's behaviour depends on the address a run cannot tell, so a step that reads some of an
address `captures(none)` keeps private, while the activation runs, is `unsupported` (`capBreach`),
as `ptrtoint` of the pointer is (`KnownGaps.lean`, "Address capture on definitions"). A read whose
answer no placement can change is defined: a null check of a pointer inside its block (`c68`).
`captures(address_is_null)` keeps nothing private: LLVM's code reads it only as `address`, so no
pass acts on a breach (`c65`; `CaptureAddress.barsRead`); llubi models no capture and gives no
answer. A `ret` of a pointer based on the parameter is the capture itself, which LLVM exploits:
UB (`StG.retCaptured`). Other threads' calls restrict as the running thread's do, an ended call
whose exit the reader has not seen by its clause (`Reg.unseenGoneBar`; `Tests/IR/Concurrency/
Thread.lean`). These cases check the steps that read the address without converting it:
* `icmp` on pointers (`StG.cmpCaptureBarred`): one block within `[0, size]` reads nothing, nor does
  a pointer inside its block compared with null; a comparison with null otherwise whether the
  address is null (`eq`, `ne`, `ugt`, `ule`; `ult` and `uge` are constant), any other the whole
  address (`LangRef c46feed:3896-3899`, `:3956-3967`), the `memmove` alias check included
  (`:3974-3990`: one run sees one answer);
* `cmpxchg` on pointers (`cmpxchgCapture`), which compares the value read with its compare
  operand as `icmp eq` does (`:4039`);
* `bitextract` off byte boundaries of a stored pointer's bytes.
`llvm.ptrmask` is not a capture (LLVM passes it through): it is not refused, but a comparison of
its result within the block reads the address when the mask aligned it beyond the block's
alignment (`Ptr.maskAnchored`); a mask that reads the address without such an anchor is refused.
Each case is checked under the clause that allows what it reads, where it is defined.
-/

namespace LLVM2Lean.Tests.IR.Sem.Pairs.Capture

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.Pairs

/-- `@f`'s body `body` runs with `%p`, an `alloca i32` of `@main` passed under `captures(clause)`,
and returns `@f`'s `i32`. `@g` is another block. -/
def capSrc (clause body : String) : String := "@g = global i32 0
define i32 @f(ptr captures(" ++ clause ++ ") %p) {
" ++ body ++ "
}
define i32 @main() {
  %p = alloca i32
  %r = call i32 @f(ptr %p)
  ret i32 %r
}"

/-- The body of a comparison `icmp <cmp>` whose `i1` answer `@f` returns as an `i32`. -/
def cmpBody (cmp : String) : String := "  %c = icmp " ++ cmp ++ "
  %r = zext i1 %c to i32
  ret i32 %r"

/-- The run is refused at a comparison that reads a private address. -/
def cmpRefused (src : String) : Bool :=
  match verdict src with
  | .unsupported why => hasSub why "a comparison that reads the address"
  | _ => false

/-! ## Comparisons -/

-- Against another block: the whole address. Refused under a clause that allows none of it.
#guard cmpRefused (capSrc "none" (cmpBody "eq ptr %p, @g"))
#guard cmpRefused (capSrc "provenance" (cmpBody "ult ptr @g, %p"))
-- `address_is_null` keeps nothing private (`c65`).
#guard verdict (capSrc "address_is_null" (cmpBody "eq ptr %p, @g")) == .ret 0
#guard verdict (capSrc "address" (cmpBody "eq ptr %p, @g")) == .ret 0
#guard verdict (capSrc "address, provenance" (cmpBody "ne ptr %p, @g")) == .ret 1

-- Against null, a pointer inside its block: every placement gives the same answer (`c68`).
#guard ["eq ptr %p, null", "ule ptr %p, null", "eq ptr null, %p", "uge ptr null, %p",
    "slt ptr %p, null", "samesign eq ptr %p, null"].all fun c =>
  verdict (capSrc "none" (cmpBody c)) == .ret 0
#guard ["ne ptr %p, null", "ugt ptr %p, null", "ult ptr null, %p", "sgt ptr %p, null"].all fun c =>
  verdict (capSrc "none" (cmpBody c)) == .ret 1
-- Outside `[0, size]`, `eq`, `ne`, `ugt`, `ule` read whether the address is null: refused.
#guard ["eq ptr %q, null", "ne ptr %q, null", "ugt ptr %q, null", "eq ptr null, %q"].all fun c =>
  cmpRefused (capSrc "none" ("  %q = getelementptr i8, ptr %p, i64 100\n" ++ cmpBody c))
#guard verdict (capSrc "address_is_null" (cmpBody "eq ptr %p, null")) == .ret 0
#guard verdict (capSrc "address_is_null" (cmpBody "ugt ptr %p, null")) == .ret 1
#guard verdict (capSrc "address_is_null" (cmpBody "ult ptr null, %p")) == .ret 1
-- `ult` and `uge` against null are constant: nothing is read.
#guard verdict (capSrc "none" (cmpBody "ult ptr %p, null")) == .ret 0
#guard verdict (capSrc "none" (cmpBody "uge ptr %p, null")) == .ret 1
#guard verdict (capSrc "none" (cmpBody "ugt ptr null, %p")) == .ret 0
-- A signed comparison, or `samesign`, outside the block also reads the sign: the whole address.
#guard cmpRefused (capSrc "none" ("  %q = getelementptr i8, ptr %p, i64 100\n" ++
  cmpBody "slt ptr %q, null"))
#guard verdict (capSrc "address_is_null" ("  %q = getelementptr i8, ptr %p, i64 100\n" ++
  cmpBody "samesign eq ptr %q, null")) == .ret 0
#guard verdict (capSrc "address" (cmpBody "slt ptr %p, null")) == .ret 0

-- One block, offsets within `[0, size]` (one past the end included): nothing is read.
#guard verdict (capSrc "none" ("  %q = getelementptr i8, ptr %p, i64 4
" ++ cmpBody "ult ptr %p, %q")) == .ret 1
#guard verdict (capSrc "none" ("  %q = getelementptr i8, ptr %p, i64 2
" ++ cmpBody "eq ptr %q, %p")) == .ret 0
-- Outside `[0, size]` the answer may wrap with the address: read.
#guard cmpRefused (capSrc "none" ("  %q = getelementptr i8, ptr %p, i64 100
" ++ cmpBody "ult ptr %p, %q"))

-- Lane-wise on vectors.
#guard cmpRefused (capSrc "none" ("  %v0 = insertelement <2 x ptr> zeroinitializer, ptr %p, i32 0
  %v1 = insertelement <2 x ptr> zeroinitializer, ptr @g, i32 0
  %vc = icmp eq <2 x ptr> %v0, %v1
  %c = extractelement <2 x i1> %vc, i32 0
  %r = zext i1 %c to i32
  ret i32 %r"))

/-! ## `cmpxchg` on pointers -/

/-- `@f` runs a `cmpxchg` on a slot holding `init`, with compare operand `cmp`, and returns its
success bit. -/
def cxBody (init cmp : String) : String := "  %s = alloca ptr
  store ptr " ++ init ++ ", ptr %s
  %x = cmpxchg ptr %s, ptr " ++ cmp ++ ", ptr null seq_cst seq_cst
  %ok = extractvalue { ptr, i1 } %x, 1
  %r = zext i1 %ok to i32
  ret i32 %r"

-- `%p` as the compare operand: a slot holding `@g` reads its whole address, as `icmp eq` does; a
-- null slot nothing, `%p` lying inside its block.
#guard cmpRefused (capSrc "none" (cxBody "@g" "%p"))
#guard verdict (capSrc "none" (cxBody "null" "%p")) == .ret 0
#guard verdict (capSrc "address_is_null" (cxBody "@g" "%p")) == .ret 0
#guard verdict (capSrc "address" (cxBody "@g" "%p")) == .ret 0
-- Without the attribute nothing is kept private.
#guard verdict ((capSrc "none" (cxBody "null" "%p")).replace "ptr captures(none) %p" "ptr %p")
  == .ret 0
-- `%p` as the value read: the same comparison from the other side.
#guard cmpRefused (capSrc "none" (cxBody "%p" "@g"))
-- `%p` against itself, one block within `[0, size]`: reads nothing.
#guard verdict (capSrc "none" (cxBody "%p" "%p")) == .ret 1

/-- LangRef's `memmove` example (`LangRef c46feed:3978-3990`): the comparison picks a copy order
and both orders copy the same bytes, so LangRef counts no capture. A run sees only the order it
takes, so the comparison is refused. -/
def memmoveSrc (clause : String) : String := "
define void @mv(ptr captures(" ++ clause ++ ") %dst, ptr captures(" ++ clause ++ ") %src) {
  %lt = icmp ult ptr %dst, %src
  %v = load i8, ptr %src
  store i8 %v, ptr %dst
  ret void
}
define i32 @main() {
  %a = alloca i8
  %b = alloca i8
  store i8 7, ptr %b
  call void @mv(ptr %a, ptr %b)
  %v = load i8, ptr %a
  %r = zext i8 %v to i32
  ret i32 %r
}"
#guard cmpRefused (memmoveSrc "none")
#guard verdict (memmoveSrc "address") == .ret 7

-- After the call the restriction is over: the caller compares the same pointer, defined.
#guard verdict ("@g = global i32 0
define void @keep(ptr captures(none) %p) {
  ret void
}
define i32 @main() {
  %p = alloca i32
  call void @keep(ptr %p)
  %c = icmp eq ptr %p, @g
  %r = zext i1 %c to i32
  ret i32 %r
}") == .ret 0

/-! ## `llvm.ptrmask` -/

/-- `@f` masks `%p` with `mask` and returns whether the result is `%p`. -/
def maskBody (mask : String) : String := "  %m = call ptr @llvm.ptrmask.p0.i64(ptr %p, i64 " ++ mask ++ ")
" ++ cmpBody "eq ptr %m, %p"

/-- `capSrc` with the `llvm.ptrmask` declaration. -/
def maskSrc (clause mask : String) : String :=
  "declare ptr @llvm.ptrmask.p0.i64(ptr, i64)\n" ++ capSrc clause (maskBody mask)

-- Clearing bits below the alloca's alignment (4) reads only the offset: defined.
#guard verdict (maskSrc "none" "-4") == .ret 1
-- Clearing bit 12 sets the offset from the address; the mask is not refused (LLVM passes it
-- through), and the comparison of the result with `%p` reads the address (`Ptr.maskAnchored`).
#guard cmpRefused (maskSrc "none" "-4096")
-- Aligning an align-4 alloca to 16: the same.
#guard cmpRefused (maskSrc "none" "-16")
-- Aligning an align-16 alloca to 16 changes nothing on any placement: defined.
#guard verdict ((maskSrc "none" "-16").replace "%p = alloca i32" "%p = alloca i32, align 16")
  == .ret 1
-- A mask with a hole above the alignment (bit 5 of an align-4 alloca) records no anchor: refused
-- at the mask.
#guard (match verdict (maskSrc "none" "-33") with
  | .unsupported why => hasSub why "llvm.ptrmask that sets an offset from the address"
  | _ => false)
#guard (match verdict (maskSrc "address" "-33") with
  | .ret _ => true
  | _ => false)
#guard (match verdict (maskSrc "address" "-4096") with
  | .ret _ => true
  | _ => false)
-- Clearing only bits at or above the address bound (2^47), as stripping a tag from the top bits
-- does, reads nothing while the offset lies in the block: the result is `%p` on every layout.
#guard verdict (maskSrc "none" "281474976710655") == .ret 1
#guard verdict (maskSrc "none" "72057594037927935") == .ret 1

/-- clang -O1 on `char first_of_line(const char *p) { return *__builtin_align_down(p, 64); }`: LLVM's
inference puts `captures(none)` on `%0` (it passes the mask through), called with `%buf + 100`, a
16-aligned buffer of 7s, its load at `align al` (clang's is 64). With or without the attribute
the load reads 7, at `align 1` and at clang's `align 64`, beyond the buffer's alignment, which the
mask's anchor gives the address (`Fixed.alignsFor`; `Memory.lean`, "Alignment after
`llvm.ptrmask`"). -/
def firstOfLine (clause : String) (al := "64") : String := "declare ptr @llvm.ptrmask.p0.i64(ptr, i64)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
define signext i8 @first_of_line(ptr nofree noundef readonly " ++ clause ++ " %0) {
  %2 = tail call align 64 ptr @llvm.ptrmask.p0.i64(ptr %0, i64 -64)
  %3 = load i8, ptr %2, align " ++ al ++ "
  ret i8 %3
}
define i32 @main() {
  %buf = alloca [256 x i8], align 16
  call void @llvm.memset.p0.i64(ptr %buf, i8 7, i64 256, i1 false)
  %p = getelementptr inbounds i8, ptr %buf, i64 100
  %c = call signext i8 @first_of_line(ptr %p)
  %r = sext i8 %c to i32
  ret i32 %r
}"
#guard verdict (firstOfLine "captures(none)" "1") == .ret 7
#guard verdict (firstOfLine "captures(none)") == .ret 7
#guard verdict (firstOfLine "" "1") == .ret 7
#guard verdict (firstOfLine "") == .ret 7

/-! ## `bitextract` of a stored pointer's bytes -/

/-- `@f` stores `%p`, reloads its 8 bytes as a `b64` and extracts the `i8` at bit `off`, returned
as an `i32`. -/
def extractSrc (clause off : String) : String := capSrc clause ("  %s = alloca ptr
  store ptr %p, ptr %s
  %b = load b64, ptr %s
  %t = bitextract i8, b64 %b, i32 " ++ off ++ "
  %r = zext i8 %t to i32
  ret i32 %r")

/-- The run is refused where an address becomes an integer. -/
def intRefused (src : String) : Bool :=
  match verdict src with
  | .unsupported why => hasSub why "made an integer while the call runs"
  | _ => false

-- On byte boundaries (`Bytes.castR`) and off them, the bits are the address's: refused.
#guard intRefused (extractSrc "none" "8")
#guard intRefused (extractSrc "none" "4")
#guard (match verdict (extractSrc "address_is_null" "4") with
  | .ret _ => true
  | _ => false)
#guard (match verdict (extractSrc "address" "4") with
  | .ret _ => true
  | _ => false)

/-- `@leak` overwrites the first byte of its `captures(none)` argument's stored bytes and reads the
eight bytes back as a pointer: the fragments are no longer the pointer's, in order, so `bitcast`
gives a pointer without provenance at the bits' address (`LangRef c46feed:13689-13690`), which
reads the argument's address (`Bytes.castR`, its pointer arm). -/
def mixedFragSrc (clause : String) : String := s!"
@observed = global i64 0
define void @leak(ptr {clause} %p) \{
  %slot = alloca ptr
  store ptr %p, ptr %slot
  store i8 0, ptr %slot
  %b = load b64, ptr %slot
  %q = bitcast b64 %b to ptr
  %a = ptrtoint ptr %q to i64
  store i64 %a, ptr @observed
  ret void
}
define i32 @main() \{
  %p = alloca i64
  call void @leak(ptr %p)
  %a = load i64, ptr @observed
  %nonzero = icmp ne i64 %a, 0
  %r = zext i1 %nonzero to i32
  ret i32 %r
}"

#guard (match verdict (mixedFragSrc "captures(none)") with
  | .unsupported why => hasSub why "made an integer while the call runs"
  | _ => false)
-- Without the clause the run is not refused.
#guard (match verdict (mixedFragSrc "") with
  | .ret _ => true
  | _ => false)

/-- **`nonnull`, `align` and `llvm.assume`'s bundles do not capture**: at a call, LLVM 23.1.6's
CaptureTracking reads only what the call says of the argument (`CaptureTracking.cpp:304` at
`llvmorg-23.1.6`): the callee's `captures` on that parameter, and `captures(none)` for an
`llvm.assume`'s bundles (`CallBase::getCaptureInfo`, `IR/Instructions.cpp:726-741`); `nonnull`
and `align` on the argument add nothing. So FunctionAttrs infers `captures(none)` on `%p` here
(`opt -passes=function-attrs`), where a comparison with null gives `captures(address_is_null)`, and
the run is defined under `captures(none)`. `!nonnull` and `!align` on a load are not tested: they
bear on the loaded pointer, not on the parameter. -/
def attrSrc : String := "
declare void @llvm.assume(i1)
define void @g(ptr nonnull align 4 captures(none) %q) {
  ret void
}
define i32 @f(ptr captures(none) %p) {
  call void @g(ptr nonnull align 4 %p)
  call void @llvm.assume(i1 true) [ \"nonnull\"(ptr %p), \"align\"(ptr %p, i64 4) ]
  ret i32 1
}
define i32 @main() {
  %p = alloca i32
  %r = call i32 @f(ptr %p)
  ret i32 %r
}"

#guard verdict attrSrc == .ret 1

/-! ## Null arguments of a `captures` parameter -/

/-- `@f` compares its `captures(none)` parameter with null and is called with null: no block's
placement can change what the call does, so nothing is kept private (LLVM's passes read the call's
`captures` only to choose placements of blocks, `CaptureTracking.cpp:302-310` at
`llvmorg-23.1.6`); the argument gets no root (`needsRoot`). -/
def nullArgSrc : String := "
define i32 @f(ptr captures(none) %p) {
  %c = icmp eq ptr %p, null
  %r = zext i1 %c to i32
  ret i32 %r
}
define i32 @main() {
  %r = call i32 @f(ptr null)
  ret i32 %r
}"

#guard verdict nullArgSrc == .ret 1
-- So for an address without provenance.
#guard verdict (nullArgSrc.replace "  %r = call i32 @f(ptr null)"
  "  %q = inttoptr i64 4096 to ptr\n  %r = call i32 @f(ptr %q)") == .ret 0
#guard verdict (nullArgSrc.replace "captures(none)" "captures(address_is_null)") == .ret 1

/-! ## A `ret` of the pointer

LangRef counts the return value as a location through which a function captures a pointer based
on its argument (`LangRef c46feed:3992-3999`), which `captures(none)` excludes; `instcombine` folds
`@main`'s comparison of the result with its `alloca` to `0` while the run compares equal
(`corpus/llvm-readings/c106-capnone-copy-routes.ll`, `ret_copy`, and its `.instcombine.ll` at 23.1.6). -/

/-- `@id` returns its `captures` parameter, or a pointer 4 bytes into it; `@main` compares the
result with its `alloca`. -/
def retSrc (clause : String) (body := "  ret ptr %p") : String := "
define ptr @id(ptr " ++ clause ++ " %p) noinline {
" ++ body ++ "
}
define i32 @main() {
  %a = alloca [2 x i32]
  %r = call ptr @id(ptr %a)
  %c = icmp eq ptr %a, %r
  %z = zext i1 %c to i32
  ret i32 %z
}"

#guard ubWith "the return captures it" (retSrc "captures(none)")
#guard ubWith "the return captures it"
  (retSrc "captures(none)" "  %q = getelementptr i8, ptr %p, i64 4\n  ret ptr %q")
-- The `ret` itself breaks the restriction: a caller that drops the result changes nothing.
#guard ubWith "the return captures it"
  ((retSrc "captures(none)").replace "  %c = icmp eq ptr %a, %r" "  %c = icmp eq ptr %a, %a")
-- A pointer stored as bytes and returned as `b64` carries its root in its fragments.
#guard ubWith "the return captures it" ("
define b64 @id(ptr captures(none) %p) noinline {
  %s = alloca ptr
  store ptr %p, ptr %s
  %b = load b64, ptr %s
  ret b64 %b
}
define i32 @main() {
  %a = alloca i32
  %r = call b64 @id(ptr %a)
  ret i32 0
}")
-- A clause that lets the address go: once the call has ended its clause is no longer known, so
-- the caller's comparison of the returned copy is refused (`StG.cmpEnded`; exact: `ret 1`, which
-- needs the clause recorded in the root). No clause: no root, defined.
#guard cmpRefused (retSrc "captures(address)")
#guard cmpRefused (retSrc "captures(address_is_null)")
#guard verdict (retSrc "") == .ret 1
-- A `ret:` list that lets the address go makes the `ret` defined (`ParamShadow.retAddr`); with
-- `provenance` captured the copy is not checked after the call, without it its comparison is.
#guard verdict (retSrc "captures(provenance, ret: address, provenance)") == .ret 1
#guard cmpRefused (retSrc "captures(ret: address)")
-- A pointer based on the parameter returned by a callee that restricts nothing, to an activation
-- whose restriction still runs: no `ret` of the restricting activation, defined.
#guard verdict ("
define ptr @pass(ptr %q) noinline {
  ret ptr %q
}
define i32 @f(ptr captures(none) %p) noinline {
  %r = call ptr @pass(ptr %p)
  %c = icmp eq ptr %r, null
  %z = zext i1 %c to i32
  ret i32 %z
}
define i32 @main() {
  %a = alloca i32
  %r = call i32 @f(ptr %a)
  ret i32 %r
}") == .ret 0

/-! ## A copy that outlives the call -/

/-- `@st` stores its argument where it outlives the call; `@main` reads the copy after the return
(`use`, which defines `%c`). -/
def endedSrc (clause use : String) : String := "
@observed = global ptr null
define void @st(ptr " ++ clause ++ " %p) noinline {
  store ptr %p, ptr @observed
  ret void
}
define i32 @main() {
  %p = alloca i32
  %o = alloca i32
  call void @st(ptr %p)
" ++ use ++ "
  %r = zext i1 %c to i32
  ret i32 %r
}"

-- The clause is no longer known once the call has ended (`StG.addrEnded`): a comparison of the
-- copy with another pointer, its conversion and an integer load of its bytes are refused.
#guard cmpRefused (endedSrc "captures(none)"
  "  %q = load ptr, ptr @observed\n  %c = icmp eq ptr %q, %o")
#guard intRefused (endedSrc "captures(none)"
  "  %q = load ptr, ptr @observed\n  %i = ptrtoint ptr %q to i64\n  %c = icmp eq i64 %i, 0")
#guard intRefused (endedSrc "captures(none)"
  "  %i = load i64, ptr @observed\n  %c = icmp eq i64 %i, 0")
-- A comparison with null is not refused; nor is a copy whose parameter let its provenance go
-- (`readonly` roots it, without `captures`).
#guard verdict (endedSrc "captures(none)"
  "  %q = load ptr, ptr @observed\n  %c = icmp eq ptr %q, null") == .ret 0
#guard verdict (endedSrc "readonly"
  "  %q = load ptr, ptr @observed\n  %i = ptrtoint ptr %q to i64\n  %c = icmp eq i64 %i, 0") == .ret 0

end LLVM2Lean.Tests.IR.Sem.Pairs.Capture
