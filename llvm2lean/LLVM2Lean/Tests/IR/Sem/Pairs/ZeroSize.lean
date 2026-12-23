import LLVM2Lean.Tests.IR.Sem.Pairs.Run

/-!
# UB/control pairs: accesses of no byte

A `load` or `store` of `{}`, `[0 x i32]` or `{ [0 x i32], {} }` touches no byte (`storeSize` 0).
Null is UB at size 0 (SimplifyCFG makes a load or store through null UB at any size,
`corpus/llvm-readings/c49-zero-null-phi-load.ll` to `c51-zero-null-store.ll`), and so is an
alignment the pointer does not have. LangRef's other rules read two ways at zero bytes and no LLVM
pass treats such an access as UB (InstCombine and `-O2` delete it, SimplifyCFG keeps it:
`c52-zero-freed.ll`, `c53-zero-far-past.ll`, `c70-zero-size-kinds.ll`), so llubi's reading settles
them (`Mem.zeroUB`): UB through a freed block, past the end, and for a store to a dead block (a
returned frame's included) or to a `constant` global of space 0. A block a `tail` call hides answers
`unsupported` (`Mem.zeroSizeAccess`): llubi models no `tail` marker. So does a store to a function
or a label address, which llubi runs as defined (`c94-zero-code-store.ll`), for now. A load from a
dead stack object reads no byte, and one past the end is in bounds: both are defined. `llvm.memcpy`
and `llvm.memset` of length 0 are no-ops whatever the pointers (`LangRef c46feed:16706`, llubi
`Interpreter.cpp:724, 790`); the C library's `memcpy` of length 0 through a pointer that is not valid
is UB (C17 7.24.1p2 with 7.1.4).
-/

namespace LLVM2Lean.Tests.IR.Sem.Pairs.ZeroSize

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.Pairs

/-- **The run answers `unsupported`, and its message contains `needle`.** -/
def unsupp (needle src : String) : Bool :=
  match verdict src with
  | .unsupported why => hasSub why needle
  | _ => false

/-- The zero-size types. -/
def tys : List String := ["{}", "[0 x i32]", "{ [0 x i32], {} }"]

/-- A load and a store of `t` through `%q`, with the attributes `ma` after the opcode. -/
def accs (t : String) (ma : String := "") : List String :=
  [s!"  %v = load {ma}{t}, ptr %q, align 4", s!"  store {ma}{t} zeroinitializer, ptr %q, align 4"]

/-- Every access of every zero-size type passes `ok`. -/
def all (ok : String → Bool) (mk : String → String) (ma : String := "") : Bool :=
  tys.all fun t => (accs t ma).all fun a => ok (mk a)

/-- `p = malloc(8)`, then `pre` (which defines `%q`), then `acc`. -/
def heap (pre acc : String) : String := s!"declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() \{
  %p = call ptr @malloc(i64 8)
{pre}
{acc}
  ret i32 0
}"

/-- `%q` at offset `d` of `p`. -/
def off (d : Nat) : String := s!"  %q = getelementptr i8, ptr %p, i64 {d}"
/-- `%q` at offset `d` of `p`, freed. -/
def freedAt (d : Nat) : String := s!"  call void @free(ptr %p)\n{off d}"
/-- `%q` null. -/
def null : String := "  %q = getelementptr i8, ptr null, i64 0"

/-- `%q` an `alloca` whose lifetime has ended. -/
def dead (acc : String) : String := s!"declare void @llvm.lifetime.end.p0(ptr)
define i32 @main() \{
  %q = alloca i32, align 4
  call void @llvm.lifetime.end.p0(ptr %q)
{acc}
  ret i32 0
}"

/-- `%q` a constant global. -/
def readOnly (acc : String) : String := s!"@c = constant i32 7, align 4
define i32 @main() \{
  %q = getelementptr i8, ptr @c, i64 0
{acc}
  ret i32 0
}"

/-- `%q` a function's address (`corpus/llvm-readings/c94-zero-code-store.ll`'s `fn_*`). -/
def code (acc : String) : String := s!"define void @g() \{
  ret void
}
define i32 @main() \{
  %q = getelementptr i8, ptr @g, i64 0
{acc}
  ret i32 0
}"

/-- `%q` a label address (`c94`'s `lbl_*`). -/
def label (acc : String) : String := s!"define i32 @t(i1 %c) \{
entry:
  br i1 %c, label %l, label %m
l:
  ret i32 1
m:
  ret i32 2
}
define i32 @main() \{
  %q = getelementptr i8, ptr blockaddress(@t, %l), i64 0
{acc}
  ret i32 0
}"

/-- `accs` at alignment 1, a code block's (`Mem.allocFunc`): a larger one is UB on some placement
of the block, the named deviation of alignment. -/
def accs1 (t : String) : List String := (accs t).map (·.replace "align 4" "align 1")

/-- `%q` an `alloca` of a frame that returned (`c70`'s `frame_*`). -/
def frame (acc : String) : String := s!"define ptr @frame() noinline \{
  %a = alloca i32, align 4
  ret ptr %a
}
define i32 @main() \{
  %q = call ptr @frame()
{acc}
  ret i32 0
}"

/-- The memory intrinsics and the C library's `memcpy`, declared before `src`. -/
def withCopies (src : String) : String := "declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare ptr @memcpy(ptr, ptr, i64)
" ++ src

/-- `llvm.memcpy` and `llvm.memset` of length 0 through `%q`, both ways for the copy. -/
def zeroCopies : List String :=
  ["  call void @llvm.memcpy.p0.p0.i64(ptr %q, ptr %q, i64 0, i1 false)",
   "  call void @llvm.memset.p0.i64(ptr %q, i8 0, i64 0, i1 false)"]

/-- A callee doing `acc` through its caller's `alloca`, called with the marker `tl`: `tail` hides
the caller's frame (a store there, and a load LLVM reads as not accessing it, `noModRef`). -/
def hidden (tl acc : String) : String := s!"define void @f(ptr %q) \{
{acc}
  ret void
}
define i32 @main() \{
  %a = alloca i32, align 4
  {tl}call void @f(ptr %a)
  ret i32 0
}"

-- Null and misalignment: UB at size 0 too, misalignment before the block's liveness.
#guard all (ubWith "null pointer dereference") (heap null)
#guard all (ubWith "misaligned access") (heap (off 1))
#guard all (ubWith "misaligned access") (heap (freedAt 1))

-- Freed, out of bounds (far past too), a store to a dead object (a returned frame's too) or to a
-- constant global: UB, llubi's reading (`c70`'s `freed_*`, `oob_*`, `lt_store`, `frame_store`,
-- `ro_store`).
#guard all (ubWith "use after free") (heap (freedAt 0))
#guard all (ubWith "out-of-bounds access") (heap (off 12))
#guard all (ubWith "out-of-bounds access") (heap (off 4096))
#guard tys.all fun t => ubWith "store to a stack object outside its lifetime" (dead (accs t)[1]!)
#guard tys.all fun t => ubWith "store to a stack object outside its lifetime" (frame (accs t)[1]!)
#guard tys.all fun t => ubWith "store to read-only memory" (readOnly (accs t)[1]!)
-- A tail-hidden frame: `unsupported` (`c70`'s `tail_load`).
#guard all (unsupp "zero-size access to a block a tail call hides") (hidden "tail ")
-- A store to a function or a label address: `unsupported`, llubi's answer (defined, `c94`'s `fn_*`,
-- `lbl_*`) not modelled (`Mem.zeroSizeAccess`); past its end (size 0) it is UB.
def codeStoreMsg : String := "zero-size store to a function, a label address"
#guard tys.all fun t => unsupp codeStoreMsg (code (accs1 t)[1]!)
#guard tys.all fun t => unsupp codeStoreMsg (label (accs1 t)[1]!)
#guard tys.all fun t => ubWith "out-of-bounds access"
  (code ((accs1 t)[1]!.replace "ptr %q" "ptr getelementptr (i8, ptr @g, i64 1)"))

-- Defined: in bounds, one past the end, a load from a dead object, the frame not hidden.
#guard all (verdict · == .ret 0) (heap (off 0))
#guard all (verdict · == .ret 0) (heap (off 8))
#guard tys.all fun t => verdict (dead (accs t)[0]!) == .ret 0
#guard tys.all fun t => verdict (readOnly (accs t)[0]!) == .ret 0
#guard tys.all fun t => verdict (code (accs1 t)[0]!) == .ret 0
#guard tys.all fun t => verdict (label (accs1 t)[0]!) == .ret 0
#guard tys.all fun t => verdict (frame (accs t)[0]!) == .ret 0
#guard all (verdict · == .ret 0) (hidden "")

-- `llvm.memcpy` and `llvm.memset` of length 0: defined through every kind of pointer (`c70`'s
-- `*_memcpy`, `*_memset`).
#guard zeroCopies.all fun c => verdict (withCopies (heap (freedAt 0) c)) == .ret 0
#guard zeroCopies.all fun c => verdict (withCopies (heap (off 4096) c)) == .ret 0
#guard zeroCopies.all fun c => verdict (withCopies (dead c)) == .ret 0
#guard zeroCopies.all fun c => verdict (withCopies (frame c)) == .ret 0
#guard zeroCopies.all fun c => verdict (withCopies (readOnly c)) == .ret 0
-- The C library's `memcpy` of length 0: UB through a freed pointer (C17), defined in bounds.
#guard ubWith "with a length of 0 (C17 7.24.1p2"
  (withCopies (heap (freedAt 0) "  %r = call ptr @memcpy(ptr %q, ptr %q, i64 0)"))
#guard verdict (withCopies (heap (off 0) "  %r = call ptr @memcpy(ptr %q, ptr %q, i64 0)")) == .ret 0

-- Volatile: the semantics runs volatile accesses of 1, 2, 4 or 8 bytes only (`IR.volatileOk`),
-- so a zero-size one is `unsupported` wherever it points, null included.
#guard all (unsupp "volatile") (heap (off 0)) "volatile "
#guard all (unsupp "volatile") (heap null) "volatile "
#guard all (unsupp "volatile") (heap (freedAt 0)) "volatile "

-- Atomic: LLVM's verifier rejects an atomic access of a type without a power-of-two size of at
-- least one byte (`LangRef c46feed:12388-12390, 12527-12528`); so does the front end.
#guard tys.all fun t => verdict (heap (off 0) s!"  %v = load atomic {t}, ptr %q seq_cst, align 4")
  matches .rejected _
#guard tys.all fun t =>
  verdict (heap (off 0) s!"  store atomic {t} zeroinitializer, ptr %q seq_cst, align 4")
  matches .rejected _

end LLVM2Lean.Tests.IR.Sem.Pairs.ZeroSize
