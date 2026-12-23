import LLVM2Lean.Frontend.Elab
import LLVM2Lean.Tests.Frontend.Elab.Basic

/-!
# Parse-time folds of constant expressions (`Elab.foldCast`, `Elab.foldBin`, `Elab.foldGep`)

`LLParser` folds every constant expression it builds (`ConstantFoldCastInstruction`,
`ConstantFoldBinaryInstruction`, `ConstantFoldGetElementPtr`, `ConstantFold.cpp` at
`llvmorg-23.1.3`), and LLVM's module holds the folded constant. Each `same t a b` below elaborates
the spelling `a` and the spelling `b` that `llvm-as | llvm-dis` 23.1.3 prints for it and checks
that they give the same constant; `differ` checks a pair LLVM keeps apart.
-/

namespace LLVM2Lean.Tests.Frontend.Elab.Fold

open LLVM2Lean FVM LLVM2Lean.Frontend LLVM2Lean.IR
open LLVM2Lean.Tests.Frontend.Elab (elab! wfOk rejects)

/-- The initialiser of `@c = global t e`, after two globals `@g` and `@h` that `e` may name. -/
def initOf (t e : String) : Option IR.Const :=
  (elab! s!"@g = global [256 x i8] zeroinitializer, align 256
@h = global [4 x i32] zeroinitializer
@c = global {t} {e}").globals[2]?.bind (·.init)

/-- `a` and `b` elaborate to the same constant (and `a` elaborates). -/
def same (t a b : String) : Bool := (initOf t a).isSome && initOf t a == initOf t b

/-- `a` and `b` elaborate to different constants. -/
def differ (t a b : String) : Bool := (initOf t a).isSome && initOf t a != initOf t b

/-! ## Binary expressions (`ConstantFold.cpp:637-994`) -/

-- Reassociation (`:951-957`): `(X + 5) + 3` is `X + 8`, both `nsw` dropped.
#guard same "i8" "add nsw (i8 add nsw (i8 ptrtoint (ptr @g to i8), i8 5), i8 3)"
  "add (i8 ptrtoint (ptr @g to i8), i8 8)"
-- The swap folds again (`:822-827`), then reassociates.
#guard same "i8" "add (i8 3, i8 add nsw (i8 ptrtoint (ptr @g to i8), i8 5))"
  "add (i8 ptrtoint (ptr @g to i8), i8 8)"
#guard same "i8" "xor (i8 xor (i8 ptrtoint (ptr @g to i8), i8 5), i8 3)"
  "xor (i8 ptrtoint (ptr @g to i8), i8 6)"
-- `(1 + X) + -1` is `X`.
#guard same "i64" "add nuw (i64 add nuw (i64 1, i64 ptrtoint (ptr @g to i64)), i64 -1)"
  "ptrtoint (ptr @g to i64)"
#guard same "i8" "add nsw (i8 ptrtoint (ptr @g to i8), i8 add (i8 1, i8 2))"
  "add nsw (i8 ptrtoint (ptr @g to i8), i8 3)"
-- `sub` is not associative: kept with its flags.
#guard same "i8" "sub nsw (i8 sub nsw (i8 ptrtoint (ptr @g to i8), i8 5), i8 3)"
  "sub nsw (i8 sub nsw (i8 ptrtoint (ptr @g to i8), i8 5), i8 3)"
#guard differ "i8" "sub nsw (i8 sub nsw (i8 ptrtoint (ptr @g to i8), i8 5), i8 3)"
  "sub (i8 ptrtoint (ptr @g to i8), i8 8)"
#guard same "i8" "add (i8 sub (i8 ptrtoint (ptr @g to i8), i8 5), i8 5)"
  "add (i8 sub (i8 ptrtoint (ptr @g to i8), i8 5), i8 5)"
-- `C1 + C2` that is itself an `add` expression: no reassociation.
#guard same "i8" "add (i8 add (i8 ptrtoint (ptr @g to i8), i8 ptrtoint (ptr @h to i8)), i8 3)"
  "add (i8 add (i8 ptrtoint (ptr @g to i8), i8 ptrtoint (ptr @h to i8)), i8 3)"
#guard same "i8"
  "add nsw (i8 add nsw (i8 ptrtoint (ptr @g to i8), i8 ptrtoint (ptr @h to i8)), i8 add (i8 ptrtoint (ptr @g to i8), i8 1))"
  "add nsw (i8 add nsw (i8 ptrtoint (ptr @g to i8), i8 ptrtoint (ptr @h to i8)), i8 add (i8 ptrtoint (ptr @g to i8), i8 1))"
-- No fold of `X - X`, as LLVM.
#guard same "i8" "sub (i8 ptrtoint (ptr @g to i8), i8 ptrtoint (ptr @g to i8))"
  "sub (i8 ptrtoint (ptr @g to i8), i8 ptrtoint (ptr @g to i8))"

-- `i1` (`:965-971`): `add` and `sub` are `xor`, without flags.
#guard same "i1" "add nuw (i1 ptrtoint (ptr @g to i1), i1 true)"
  "xor (i1 ptrtoint (ptr @g to i1), i1 true)"
#guard same "i1" "sub nuw (i1 true, i1 ptrtoint (ptr @g to i1))"
  "xor (i1 ptrtoint (ptr @g to i1), i1 true)"
#guard same "i1" "sub nuw (i1 ptrtoint (ptr @g to i1), i1 true)"
  "xor (i1 ptrtoint (ptr @g to i1), i1 true)"
#guard same "i1" "add (i1 ptrtoint (ptr @g to i1), i1 ptrtoint (ptr @h to i1))"
  "xor (i1 ptrtoint (ptr @g to i1), i1 ptrtoint (ptr @h to i1))"
#guard same "i1" "sub (i1 ptrtoint (ptr @g to i1), i1 ptrtoint (ptr @g to i1))"
  "xor (i1 ptrtoint (ptr @g to i1), i1 ptrtoint (ptr @g to i1))"
#guard same "i1"
  "add nsw (i1 add nsw (i1 ptrtoint (ptr @g to i1), i1 true), i1 ptrtoint (ptr @h to i1))"
  "xor (i1 xor (i1 ptrtoint (ptr @g to i1), i1 true), i1 ptrtoint (ptr @h to i1))"
-- `(X xor 1) xor 1` reassociates to `X xor 0`, which is `X`.
#guard same "i1" "xor (i1 add (i1 ptrtoint (ptr @g to i1), i1 true), i1 true)"
  "ptrtoint (ptr @g to i1)"
#guard same "i1" "add nuw (i1 true, i1 ptrtoint (ptr @g to i1))"
  "xor (i1 ptrtoint (ptr @g to i1), i1 true)"

/-! ## Conversions (`ConstantFold.cpp:163-319`), before the binary fold -/

#guard same "i32" "add nsw (i32 trunc (i64 2147483647 to i32), i32 1)" "-2147483648"
#guard same "i32" "sub nuw (i32 ptrtoint (ptr null to i32), i32 1)" "-1"
#guard same "ptr" "inttoptr (i64 0 to ptr)" "null"
#guard same "i64" "ptrtoint (ptr getelementptr (i32, ptr null, i64 0) to i64)" "0"
#guard same "i64" "bitcast (double 1.0 to i64)" "4607182418800017408"
#guard same "i64" "bitcast (<2 x i32> <i32 -1, i32 -1> to i64)" "-1"
#guard same "i32" "xor (i32 trunc (i64 undef to i32), i32 undef)" "0"
#guard same "half" "bitcast (bfloat 1.0 to half)" "1.875"
#guard same "i16" "bitcast (half 0xH8000 to i16)" "-32768"
#guard same "float" "bitcast (i32 -1 to float)" "0xFFFFFFFFE0000000"
#guard same "i32" "trunc (i64 poison to i32)" "poison"
-- A scalar literal cast to a vector goes through a one-lane vector (`FoldBitCast`).
#guard same "<2 x i32>" "bitcast (i64 5 to <2 x i32>)" "bitcast (<1 x i64> splat (i64 5) to <2 x i32>)"
#guard same "<1 x float>" "bitcast (i32 5 to <1 x float>)" "splat (float 7.006490e-45)"
#guard same "<2 x i16>" "bitcast (i32 -1 to <2 x i16>)" "splat (i16 -1)"
#guard same "<2 x float>" "bitcast (<2 x i32> <i32 1, i32 2> to <2 x float>)"
  "<float 1.401300e-45, float 2.802600e-45>"
-- A conversion of a conversion (`foldConstantCastPair`, `ConstantFold.cpp:182-189`): merged as
-- `CastInst::isEliminableCastPair` merges it without a data layout.
#guard same "i8" "trunc (i64 ptrtoint (ptr @g to i64) to i8)" "ptrtoint (ptr @g to i8)"
#guard same "i16" "trunc (i32 trunc (i64 ptrtoint (ptr @g to i64) to i32) to i16)"
  "ptrtoint (ptr @g to i16)"
#guard same "i32" "trunc (i64 sub (i64 ptrtoint (ptr @g to i64), i64 0) to i32)"
  "ptrtoint (ptr @g to i32)"
-- Without a data layout, `inttoptr`/`ptrtoint` pairs stay.
#guard same "ptr" "inttoptr (i64 ptrtoint (ptr @g to i64) to ptr)"
  "inttoptr (i64 ptrtoint (ptr @g to i64) to ptr)"
#guard differ "ptr" "inttoptr (i64 ptrtoint (ptr @g to i64) to ptr)" "@g"
#guard same "i64" "ptrtoint (ptr inttoptr (i64 5 to ptr) to i64)"
  "ptrtoint (ptr inttoptr (i64 5 to ptr) to i64)"
-- An illegal conversion is not folded, so the checker still rejects it.
#guard !wfOk "@c = global i64 trunc (i32 0 to i64)"
#guard !wfOk "@c = global ptr inttoptr (ptr null to ptr)"
-- Through a byte type (a byte constant is `bitcast (iN k to bN)`), a pair whose merge would be an
-- illegal conversion is kept: the module is well-formed, as LangRef defines these values
-- (`LangRef c46feed:13686-13690`, `:13713-13716`).
#guard wfOk "@c = global ptr bitcast (b64 5 to ptr)"
#guard wfOk "@g = global i32 0
@c = global i64 bitcast (b64 bitcast (ptr @g to b64) to i64)"
#guard wfOk "@c = global b64 bitcast (ptr inttoptr (i64 5 to ptr) to b64)"
#guard differ "i64" "bitcast (b64 bitcast (ptr @g to b64) to i64)" "bitcast (ptr @g to i64)"
-- A legal merge through a byte type still folds.
#guard same "float" "bitcast (b32 bitcast (i32 1065353216 to b32) to float)" "1.0"
#guard same "ptr" "bitcast (b64 bitcast (ptr @g to b64) to ptr)" "@g"
-- A byte value converted out of its byte type and back is not merged: the `i64` in between
-- strips `@g`'s provenance (LLVM 23.1.5 merges it into `bitcast (ptr @g to b64)`).
#guard differ "b64" "bitcast (i64 bitcast (b64 bitcast (ptr @g to b64) to i64) to b64)"
  "bitcast (ptr @g to b64)"

/-! ## `getelementptr` (`ConstantFold.cpp:1349-1380`) -/

#guard same "ptr" "getelementptr inbounds (i32, ptr @h, i64 poison)" "@h"
#guard same "ptr" "getelementptr ([4 x i32], ptr @h, i64 0, i64 undef)" "@h"
#guard same "ptr" "getelementptr (i32, ptr @h, i32 trunc (i64 undef to i32))" "@h"
#guard same "ptr" "getelementptr (i8, ptr poison, i64 1)" "poison"
#guard same "ptr" "getelementptr (i8, ptr undef, i64 1)" "undef"
-- `inrange` keeps the expression.
#guard differ "ptr" "getelementptr inrange(0, 4) ([4 x i32], ptr @h, i64 0, i64 0)" "@h"
#guard differ "ptr" "getelementptr (i32, ptr @h, i64 1)" "@h"
-- An invalid index path is not folded, so the checker still rejects it (LLVM: "invalid
-- getelementptr indices").
#guard !wfOk "@h = global [4 x i32] zeroinitializer
@c = global ptr getelementptr ({ i32 }, ptr @h, i64 0, i64 0)"

/-! ## Phi entries LLVM folds alike -/

#guard wfOk "@g = global [4 x i32] zeroinitializer
define void @f(i1 %c) {
entry:
  br i1 %c, label %j, label %j
j:
  %p = phi i32 [ add (i32 add (i32 ptrtoint (ptr @g to i32), i32 1), i32 2), %entry ], [ add (i32 ptrtoint (ptr @g to i32), i32 3), %entry ]
  ret void
}"

end LLVM2Lean.Tests.Frontend.Elab.Fold
