import LLVM2Lean.Frontend.Elab
import LLVM2Lean.Tests.Frontend.Elab.Basic

/-!
# Front-end rejections that match LLVM's parser and verifier

Each `#guard` is a minimal module that `llvm-as` (LLVM 23.1.3) rejects, with a fragment of our
error message; or one that `llvm-as` accepts, which we must accept too (`wfOk`), or reject as
`unsupported` where we say so. The FP guards compare `FpLit.bits` with the bits `llvm-as | llvm-dis`
gives.
-/

namespace LLVM2Lean.Tests.Frontend.Elab.Checker

open LLVM2Lean FVM LLVM2Lean.Frontend LLVM2Lean.IR
open LLVM2Lean.Tests.Frontend.Elab (errOf wfOk rejects elab! block)

/-! ## Switch cases have the type of the condition

`Verifier::visitSwitchInst`: "Switch constants must all be same type as switch value!". -/

#guard rejects "
define void @f(i8 %x) {
entry:
  switch i8 %x, label %d [ i32 257, label %a ]
a:
  ret void
d:
  ret void
}" "switch case"
#guard wfOk "
define void @f(i8 %x) {
entry:
  switch i8 %x, label %d [ i8 -1, label %a ]
a:
  ret void
d:
  ret void
}"

/-! ## The entry block has no predecessor, reachable or not

`Verifier::visitFunction`: "Entry block to function must not have predecessors!". The edge from an
unreachable block is checked before the elaborator drops that block. -/

#guard rejects "
define void @f() {
entry:
  ret void
dead:
  br label %entry
}" "the entry block %entry has a predecessor, %dead"
#guard rejects "
define void @f(i1 %c) {
entry:
  br i1 %c, label %a, label %entry
a:
  ret void
}" "has a predecessor"

/-! ## No NUL in a quoted name

`LLLexer` (`LexVar`, `LexQuote`, `LexDollar`): "NUL character is not allowed in names", for a
local, a global, a quoted label and a comdat. A string constant may hold NUL. -/

#guard rejects "
define i32 @main() {
entry:
  ret i32 0
\"a\\00b\":
  ret i32 1
}" "NUL character"
#guard rejects "
$\"c\\00d\" = comdat any
@g = global i32 0, comdat($\"c\\00d\")" "NUL character"
#guard rejects "@\"g\\00h\" = global i32 0" "NUL character"
#guard rejects "
define void @f() {
  %\"x\\00y\" = add i32 0, 0
  ret void
}" "NUL character"
#guard wfOk "@s = global [2 x i8] c\"a\\00\""

/-! ## A `0x` double pattern of a narrower type converts without loss

`LLParser` (`ValID::t_APFloat`, `ConstantFP::isValueValidForType`): "floating point constant
invalid for type" when `APFloat::convert` loses information. A NaN loses the fraction bits the
narrower type lacks: they must be zero. Quiet and signalling NaNs keep their kind and payload.
Expected bits from `llvm-as | llvm-dis` (LLVM 23.1.3). -/

open LLVM2Lean.Frontend.Elab in
def fp (t : IR.FTy) (s : String) : Option Nat := (FpLit.bits t s).toOption

-- Payload lost: rejected (it used to become an infinity).
#guard fp .float "0x7FF0000000000001" == none
#guard fp .float "0x7FF8000000000001" == none
#guard fp .float "0x7FF0000010000000" == none
#guard fp .half "0x7FF8000000000001" == none
#guard fp .half "0x7FF0020000000000" == none
#guard fp .bfloat "0x7FF0100000000000" == none
#guard fp .bfloat "0x7FF8000000000001" == none
-- Payload kept: quiet NaNs stay quiet, signalling NaNs stay signalling.
#guard fp .float "0x7FF8000000000000" == some 0x7FC00000
#guard fp .float "0xFFF8000000000000" == some 0xFFC00000
#guard fp .float "0x7FF0000020000000" == some 0x7F800001
#guard fp .float "0x7FF4000000000000" == some 0x7FA00000
#guard fp .half "0x7FF8000000000000" == some 0x7E00
#guard fp .half "0x7FF0040000000000" == some 0x7C01
#guard fp .bfloat "0x7FF0200000000000" == some 0x7F81
-- Infinities convert; `double` takes any pattern.
#guard fp .float "0x7FF0000000000000" == some 0x7F800000
#guard fp .half "0x7FF0000000000000" == some 0x7C00
#guard fp .double "0x7FF0000000000001" == some 0x7FF0000000000001
-- `fp128` and `x86_fp80` constants are not double patterns ("does not have type").
#guard fp .fp128 "0x3FF0000000000000" == none
#guard fp .fp128 "0x7FF8000000000000" == none
#guard fp .x86_fp80 "0x3FF0000000000000" == none
#guard rejects "@g = global float 0x7FF0000000000001" "invalid for type float"

/-! ## Duplicate phi entries are compared by value

`Verifier::visitBasicBlock` compares the incoming `Value`s, which LLVM uniques: two spellings of
one constant are one value. -/

/-- A phi of type `t` in a block that `entry` reaches by both edges of a `br`, with entries `a`
and `b` for `entry`. -/
def dupPhi (t a b : String) : String := s!"
define void @f(i1 %c) \{
entry:
  br i1 %c, label %j, label %j
j:
  %p = phi {t} [ {a}, %entry ], [ {b}, %entry ]
  ret void
}"

-- Accepted by `llvm-as`.
#guard wfOk (dupPhi "i8" "255" "-1")
#guard wfOk (dupPhi "i1" "true" "1")
#guard wfOk (dupPhi "i1" "true" "-1")
#guard wfOk (dupPhi "ptr" "null" "zeroinitializer")
#guard wfOk (dupPhi "i32" "0" "zeroinitializer")
#guard wfOk (dupPhi "double" "0.0" "zeroinitializer")
#guard wfOk (dupPhi "double" "1.0" "0x3FF0000000000000")
#guard wfOk (dupPhi "{i32, i32}" "zeroinitializer" "{i32 0, i32 0}")
#guard wfOk (dupPhi "{i32, i32}" "undef" "{i32 undef, i32 undef}")
#guard wfOk (dupPhi "{i32, i32}" "poison" "{i32 poison, i32 poison}")
#guard wfOk (dupPhi "{ptr, float}" "{ptr null, float 0.0}" "zeroinitializer")
#guard wfOk (dupPhi "<2 x i32>" "<i32 1, i32 1>" "splat (i32 1)")
#guard wfOk (dupPhi "<2 x ptr>" "zeroinitializer" "<ptr null, ptr null>")
#guard wfOk (dupPhi "[2 x {i32}]" "[{i32} zeroinitializer, {i32} {i32 0}]" "zeroinitializer")
#guard wfOk (dupPhi "{}" "zeroinitializer" "{}")
-- Rejected by `llvm-as`: different values.
#guard rejects (dupPhi "i32" "0" "1") "different values"
#guard rejects (dupPhi "i32" "undef" "poison") "different values"
#guard rejects (dupPhi "double" "-0.0" "0.0") "different values"
#guard rejects (dupPhi "{float}" "{float -0.0}" "zeroinitializer") "different values"
#guard rejects (dupPhi "{i32, i32}" "undef" "{i32 undef, i32 poison}") "different values"
#guard rejects (dupPhi "{i32, i32}" "zeroinitializer" "{i32 0, i32 poison}") "different values"
#guard rejects (dupPhi "[2 x i32]" "[i32 undef, i32 poison]" "undef") "different values"
-- An alias is a `Value` of its own, not its aliasee.
#guard rejects s!"@g = global i32 0
@al = alias i32, ptr @g
{dupPhi "ptr" "@g" "@al"}" "different values"
#guard wfOk s!"@g = global i32 0
{dupPhi "ptr" "@g" "@g"}"

/-! Binary constant expressions are folded as `LLParser` folds them (`ConstantExpr::get` →
`ConstantFoldBinaryInstruction`; `Elab.foldBin`), flags dropped; `[]` is `poison`. Each verdict
is `llvm-as` 23.1.3's. -/

#guard wfOk (dupPhi "i32" "add (i32 1, i32 2)" "3")
#guard wfOk (dupPhi "i32" "add nsw (i32 2147483647, i32 1)" "-2147483648")
#guard wfOk (dupPhi "i8" "sub (i8 0, i8 1)" "-1")
#guard wfOk (dupPhi "i32" "xor (i32 undef, i32 undef)" "0")
#guard wfOk (dupPhi "i32" "sub (i32 undef, i32 1)" "undef")
#guard wfOk (dupPhi "i32" "sub (i32 0, i32 undef)" "undef")
#guard wfOk (dupPhi "i32" "add (i32 poison, i32 undef)" "poison")
#guard wfOk (dupPhi "i32" "add (i32 0, i32 poison)" "poison")
#guard wfOk (dupPhi "[0 x i32]" "[]" "poison")
#guard rejects (dupPhi "i32" "sub (i32 undef, i32 undef)" "0") "different values"
#guard rejects (dupPhi "[0 x i32]" "[]" "zeroinitializer") "different values"
-- With an operand that is not a literal: the literal moves to the right, and the flags go.
def dupPhiG (t a b : String) : String := "@g = global i32 0\n" ++ dupPhi t a b
#guard wfOk (dupPhiG "i64" "add nsw (i64 5, i64 ptrtoint (ptr @g to i64))"
  "add (i64 ptrtoint (ptr @g to i64), i64 5)")
#guard wfOk (dupPhiG "i64" "sub (i64 ptrtoint (ptr @g to i64), i64 0)" "ptrtoint (ptr @g to i64)")
#guard rejects (dupPhiG "i64" "add nsw (i64 5, i64 ptrtoint (ptr @g to i64))"
  "add nsw (i64 ptrtoint (ptr @g to i64), i64 5)") "different values"
-- The fold is the constant's meaning: `nsw` does not make the folded overflow poison.
#guard match (elab! "@g = global i32 add nsw (i32 2147483647, i32 1)").globals[0]!.init with
  | some (.int 32 k) => k == BitVec.ofInt 32 (-2147483648)
  | _ => false

/-! ## `ppc_fp128` is rejected

It is PowerPC's double-double; the semantics fixes x86-64 Linux. -/

#guard rejects "@g = global ppc_fp128 0xM3FF00000000000000000000000000000" "PowerPC"
#guard rejects "
define void @f(ppc_fp128 %x) {
  ret void
}" "PowerPC"
#guard rejects "@g = global fp128 0xM3FF00000000000000000000000000000" "PowerPC"

/-! ## Unreachable blocks are checked too

LLVM's parser and verifier check every block; the elaborator drops the unreachable ones after
checking each of their statements (`Elab.Dead`). Rejected by `llvm-as`: -/

/-- A `main` whose block `%dead` is unreachable, with `body`, the declarations `decls` and the
module-level text `post` (metadata). -/
def deadSrc (body : String) (decls post : String := "") : String := s!"{decls}
define i32 @main() \{
entry:
  ret i32 0
dead:
{body}
}
{post}"

#guard rejects (deadSrc "  %x = trunc i32 1 to i64\n  ret i32 0") "illegal"
#guard rejects (deadSrc "  call void (i32) @f()\n  ret i32 0" "declare void @f(i32)") "arguments"
#guard rejects (deadSrc "  %r = call i32 @llvm.umax.i32(i32 1)\n  ret i32 %r"
  "declare i32 @llvm.umax.i32(i32, i32)") "unreachable code"
#guard rejects (deadSrc "  %p = alloca i32\n  %v = load i32, ptr %p, !nonnull !0\n  ret i32 %v"
  (post := "!0 = !{}")) "metadata"
#guard rejects (deadSrc "  ret i64 0") "unreachable code"
#guard rejects (deadSrc "  %x = select i32 1, i32 2, i32 3\n  ret i32 %x") "select"
#guard rejects (deadSrc "  switch i32 1, label %e [ i8 1, label %e ]\ne:\n  ret i32 0")
  "switch case of type i8"
#guard rejects (deadSrc "  %x = add i32 %nope, 1\n  ret i32 %x") "undefined value %nope"
-- A phi entry from an unreachable block into a reachable one.
#guard rejects "
define i32 @main() {
entry:
  br label %exit
dead:
  br label %exit
exit:
  %p = phi i32 [ 0, %entry ], [ 1.0, %dead ]
  ret i32 %p
}" "1.0"
-- A local defined twice, once in an unreachable block ("multiple definition of local value"): the
-- parser rejects it.
#guard rejects "
define i32 @main() {
entry:
  %x = add i32 1, 2
  ret i32 %x
dead:
  %x = add i32 3, 4
  ret i32 %x
}" "redefinition of local value '%x'"

/-! Accepted by `llvm-as`: LLVM checks no dominance in unreachable code. -/

-- A use before its definition.
#guard wfOk (deadSrc "  %a = add i32 %b, 1\n  %b = add i32 2, 3\n  ret i32 %a")
-- A value of a reachable block that does not dominate the use.
#guard wfOk "
define i32 @main(i1 %c) {
entry:
  br i1 %c, label %a, label %b
a:
  %x = add i32 1, 2
  ret i32 %x
b:
  ret i32 0
dead:
  ret i32 %x
}"
-- An unreachable loop with phis, leaving through a block that is unreachable too.
#guard wfOk "
define i32 @main() {
entry:
  ret i32 0
h:
  %i = phi i32 [ 0, %p ], [ %n, %h ]
  %j = phi i32 [ 1, %p ], [ %i, %h ]
  %n = add i32 %i, %j
  %c = icmp slt i32 %n, 10
  br i1 %c, label %h, label %x
p:
  br label %h
x:
  ret i32 %n
}"
-- Lifetime markers on `alloca`s, one of a reachable block.
#guard wfOk "
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
define i32 @main() {
entry:
  %p = alloca i32
  store i32 0, ptr %p
  %v = load i32, ptr %p
  ret i32 %v
dead:
  call void @llvm.lifetime.start.p0(ptr %p)
  %q = alloca i64
  call void @llvm.lifetime.start.p0(ptr %q)
  call void @llvm.lifetime.end.p0(ptr %q)
  ret i32 1
}"
-- A `musttail` call, followed by its `ret`.
#guard wfOk "
define i32 @g(i32 %a) {
  ret i32 %a
}
define i32 @f(i32 %a) {
entry:
  ret i32 0
dead:
  %r = musttail call i32 @g(i32 %a)
  ret i32 %r
}"
-- An `invoke`: its result flows into a phi, its unwind edge into a landing pad.
#guard wfOk "
declare i32 @__gxx_personality_v0(...)
declare i32 @g(i32)
define i32 @main() personality ptr @__gxx_personality_v0 {
entry:
  ret i32 0
dead:
  %r = invoke i32 @g(i32 1) to label %ok unwind label %lp
ok:
  %s = phi i32 [ %r, %dead ]
  ret i32 %s
lp:
  %l = landingpad { ptr, i32 } cleanup
  resume { ptr, i32 } %l
}"
-- An edge into a reachable block, a `switch` with two edges to one block, `llvm.dbg.value`.
#guard wfOk "
define i32 @main() {
entry:
  br label %exit
dead:
  %d = add i32 5, 6
  br label %exit
exit:
  %p = phi i32 [ 0, %entry ], [ %d, %dead ]
  ret i32 %p
}"
#guard wfOk "
define i32 @f(i32 %x) {
entry:
  ret i32 0
dead:
  switch i32 %x, label %a [ i32 1, label %b
                            i32 2, label %b ]
a:
  ret i32 1
b:
  %q = phi i32 [ %x, %dead ], [ %x, %dead ]
  ret i32 %q
}"
#guard wfOk (deadSrc "  %a = add i32 1, 2
  call void @llvm.dbg.value(metadata i32 %a, metadata !1, metadata !DIExpression())
  ret i32 %a" "declare void @llvm.dbg.value(metadata, metadata, metadata)" "!1 = !{}")
-- An edge into a reachable block whose phi reads its own value on that edge (found by `pbt`).
#guard wfOk "
define i32 @f() {
bb0:
  br label %bb1
bb3:
  br i1 0, label %bb3, label %bb1
bb1:
  %v1 = phi i32 [ 0, %bb0 ], [ %v1, %bb3 ]
  ret i32 0
}"
-- Values that read themselves or each other in a cycle: skipped, not checked.
#guard wfOk (deadSrc "  %a = add i32 %a, 1\n  ret i32 %a")
#guard wfOk "
define i32 @main() {
entry:
  ret i32 0
u:
  %a = add i32 %b, 1
  br label %v
v:
  %b = add i32 %a, 1
  br label %u
}"
-- An `invoke` result that a phi of its unwind destination reads (no dominance there).
#guard wfOk "
declare i32 @__gxx_personality_v0(...)
declare i32 @g()
define i32 @main() personality ptr @__gxx_personality_v0 {
entry:
  ret i32 0
dead:
  %r = invoke i32 @g() to label %ok unwind label %lp
ok:
  ret i32 0
lp:
  %p = phi i32 [ %r, %dead ]
  %x = landingpad { ptr, i32 } cleanup
  ret i32 %p
}"

/-! Constructs the semantics does not support, in unreachable code: skipped with the statements that
read their results (`ErrKind`), never a rejection of the module. Accepted by `llvm-as`; Clang -O0
emits such blocks for a label after a `return`. -/

#guard wfOk
  (deadSrc "  %c = fcmp fast olt double 1.0, 2.0\n  %z = zext i1 %c to i32\n  ret i32 %z")
#guard wfOk
  (deadSrc "  %x = fadd fast double 1.0, 2.0\n  %y = fptosi double %x to i32\n  ret i32 %y")
#guard wfOk (deadSrc "  %r = call i32 asm \"movl $1, $0\", \"=r,r\"(i32 1)\n  ret i32 %r")
#guard wfOk (deadSrc "  %v = va_arg ptr null, i32\n  ret i32 %v")
#guard wfOk (deadSrc "  callbr void asm \"\", \"!i\"() to label %a [label %a]\na:\n  ret i32 0")
-- A phi reading a skipped value, in an unreachable block; the edge from a skipped terminator.
#guard wfOk "
define i32 @main(double %d) {
entry:
  ret i32 0
u:
  %c = fcmp fast olt double %d, 2.0
  br i1 %c, label %v, label %w
v:
  %p = phi i1 [ %c, %u ]
  br label %w
w:
  ret i32 1
}"
-- Invalid IR next to an unsupported construct still rejects.
#guard rejects
  (deadSrc "  %c = fcmp fast olt double 1.0, 2.0\n  %x = trunc i32 1 to i64\n  ret i32 0")
  "illegal"
-- The same constructs reachable: rejected as unsupported.
#guard rejects "
define i32 @main() {
  %c = fcmp fast olt double 1.0, 2.0
  ret i32 0
}" "unsupported fast-math flag fast on fcmp"

/-! The block-grouping rule on unreachable blocks (`Verifier::visitPHINode`: "PHI nodes not grouped at
top of basic block!"; `visitLandingPadInst`: "LandingPadInst not the first non-PHI instruction in
the block."). -/

#guard rejects "
define i32 @main() {
entry:
  ret i32 0
d1:
  br label %d2
d2:
  %a = add i32 1, 2
  %p = phi i32 [ 1, %d1 ]
  ret i32 0
}" "unreachable block %d2: instruction %p: phi after a non-phi instruction"
#guard rejects "
declare i32 @__gxx_personality_v0(...)
define i32 @main() personality ptr @__gxx_personality_v0 {
entry:
  ret i32 0
d1:
  %a = add i32 1, 2
  %x = landingpad i32 cleanup
  ret i32 1
}" "landingpad is not the first non-phi instruction"
#guard rejects "
declare i32 @__gxx_personality_v0(...)
declare void @g()
define i32 @main() personality ptr @__gxx_personality_v0 {
entry:
  ret i32 0
d1:
  invoke void @g() to label %d1 unwind label %lp
lp:
  %x = landingpad i32 cleanup
  %y = landingpad i32 cleanup
  ret i32 1
}" "instruction %y: landingpad is not the first non-phi instruction"

/-! Messages name the source values, not the names made for a check. -/

def deadStubSrc := "
define i32 @main() {
entry:
  ret i32 0
d1:
  br label %d2
d2:
  %p = phi i32 [ 1.0, %d1 ]
  ret i32 %p
}"
#guard rejects deadStubSrc "terminator: phi %p:"
#guard ((errOf deadStubSrc).splitOn "\x00").length == 1
-- A `musttail` call followed by a branch: the musttail rule, not an undefined block.
#guard rejects "
define i32 @g() {
  ret i32 0
}
define i32 @main() {
entry:
  ret i32 0
dead:
  %r = musttail call i32 @g()
  br label %x
x:
  ret i32 %r
}" "musttail call is not followed by a ret"

/-! ## `blockaddress` of an unreachable block

Valid IR: the block keeps a label after the reachable ones, with an address and no code
(`IR.Func.deadLabels`); an `indirectbr` to it is UB, since the blocks it lists are reachable. -/

def deadAddrSrc := "
define void @main() {
entry:
  indirectbr ptr blockaddress(@main, %bb2), [label %exit]
bb2:
  br label %exit
exit:
  ret void
}"

#guard wfOk deadAddrSrc
#guard match (elab! deadAddrSrc).funcs[0]? with
  | some f => f.blocks.size == 2 && f.deadLabels == 1 && match (f.blocks[0]!).term with
    | .indirectbr (.const (.blockaddr 0 2)) [⟨1, []⟩] => true
    | _ => false
  | none => false
-- An unreachable block whose address is not taken gets no label.
#guard (elab! (deadSrc "  ret i32 1")).funcs[0]!.deadLabels == 0
-- A block that does not exist.
#guard rejects "
@a = global ptr blockaddress(@main, %nope)
define i32 @main() {
entry:
  ret i32 0
}" "blockaddress of %nope, which is not a block of @main"

/-! ## A structure index of `getelementptr` is an `i32` constant

`LLParser::parseGetElementPtr` / `Verifier::visitGetElementPtrInst`: "invalid getelementptr
indices" (`StructType::indexValid`: 32-bit integer constants only). -/

def gepSrc (idx : String) : String := s!"
define i32 @main() \{
entry:
  %p = alloca \{ i32, i32 }
  %q = getelementptr \{ i32, i32 }, ptr %p, i64 0, {idx}
  ret i32 0
}"
#guard !wfOk (gepSrc "i64 1")
#guard !wfOk (gepSrc "i8 1")
#guard wfOk (gepSrc "i32 1")
#guard wfOk (gepSrc "i32 zeroinitializer")
#guard !wfOk (gepSrc "i64 zeroinitializer")
-- The same rule inside a constant expression.
#guard !wfOk "@g = global { i32, i32 } zeroinitializer
@h = global ptr getelementptr ({ i32, i32 }, ptr @g, i64 0, i64 1)"
#guard wfOk "@g = global { i32, i32 } zeroinitializer
@h = global ptr getelementptr ({ i32, i32 }, ptr @g, i64 0, i32 1)"
-- `i32 zeroinitializer` is `i32 0` there too: in an initialiser, an alias, a metadata constant.
def gepZeroSrc (idx where_ : String) : String :=
  let gep := s!"getelementptr (\{ i32, i32 }, ptr @g, i64 0, {idx})"
  let g := "@g = global { i32, i32 } zeroinitializer"
  match where_ with
  | "global" => s!"{g}\n@h = global ptr {gep}"
  | "alias" => s!"{g}\n@a = alias i32, {gep}"
  | _ => s!"{g}\n!llvm.foo = !\{!0}\n!0 = !\{ptr {gep}}"
#guard ["global", "alias", "md"].all fun w => wfOk (gepZeroSrc "i32 zeroinitializer" w)
#guard ["global", "alias", "md"].all fun w => !wfOk (gepZeroSrc "i64 zeroinitializer" w)

/-! ## Unreachable landing pads and phis that no block reaches

A landing pad in a block no block branches to is checked on an unwind edge made for it
(`Elab.Dead`); a phi there has entries and no predecessor. -/

def orphanLp (pers clause : String) : String := s!"declare i32 @__gxx_personality_v0(...)
@ti = external global ptr
define i32 @main(){pers} \{
entry:
  ret i32 0
orphan:
  %lp = landingpad \{ ptr, i32 } {clause}
  ret i32 0
}"
#guard rejects (orphanLp "" "cleanup") "personality"
#guard !wfOk (orphanLp " personality ptr @__gxx_personality_v0" "catch i32 7")
#guard wfOk (orphanLp " personality ptr @__gxx_personality_v0" "catch ptr @ti")
#guard wfOk (orphanLp " personality ptr @__gxx_personality_v0" "cleanup")
#guard rejects "
define i32 @main() {
entry:
  ret i32 0
orphan:
  %x = phi i32 [ 1, %entry ]
  ret i32 %x
}" "one entry per predecessor"

/-! ## Value metadata on calls

`!range` may annotate a call; `!nonnull`, `!noundef`, `!align` only a load
(`Verifier::visitInstruction`). -/

def callMd (t md node : String) : String := s!"declare {t} @f()
define void @g() \{
  %v = call {t} @f(), !{md} !0
  ret void
}
!0 = !\{{node}}"
#guard rejects (callMd "ptr" "nonnull" "") "nonnull applies only to load instructions"
#guard rejects (callMd "i32" "noundef" "") "noundef applies only to load instructions"
#guard rejects (callMd "ptr" "align" "i64 8") "align applies only to load instructions"
#guard wfOk (callMd "i32" "range" "i32 0, i32 10")
-- In an unreachable block too.
#guard rejects (deadSrc "  %v = call ptr @f(), !nonnull !0\n  ret i32 0" "declare ptr @f()"
  "!0 = !{}") "nonnull applies only"

/-! ## `llvm.assume` operand bundles -/

def assumeSrc (cond bundle : String) : String := s!"declare void @llvm.assume(i1)
define void @g(ptr %p) \{
  call void @llvm.assume(i1 {cond}) [ {bundle} ]
  ret void
}"
#guard rejects (assumeSrc "false" "\"align\"(ptr %p, i64 4)") "must have i1 true condition"
#guard rejects (assumeSrc "true" "\"align\"(ptr %p, i128 4)") "maximum width of 64 bits"
#guard rejects (assumeSrc "true" "\"align\"(ptr %p, i64 4, i128 0)") "maximum width of 64 bits"
#guard rejects (assumeSrc "true" "\"cold\"(i32 1)") "cold assumptions should have no arguments"
#guard wfOk (assumeSrc "true" "\"align\"(ptr %p, i64 4, i32 0)")
#guard wfOk (assumeSrc "1" "\"cold\"()")

/-! ## Parameter and function attributes

`Verifier::verifyParameterAttrs`, `verifyFunctionAttrs` (`Elab.Verify`), on declarations,
definitions and call sites. -/

#guard rejects "declare void @f(ptr readnone readonly)" "'readnone and readonly' are incompatible"
#guard rejects "declare void @f(ptr readnone writeonly)" "'readnone and writeonly'"
#guard rejects "declare void @f(ptr readonly writeonly)" "'readonly and writeonly'"
#guard rejects "declare void @f(ptr writable readnone)" "writable and readnone"
#guard rejects "declare void @f(ptr writable readonly)" "writable and readonly"
#guard rejects "declare void @f(ptr writable) memory(read)" "memory without argmem: write"
#guard rejects "declare void @f(ptr writable) readonly" "memory without argmem: write"
#guard wfOk "declare void @f(ptr writable) memory(read, argmem: readwrite)"
#guard rejects "declare void @f(ptr byval(i32) nest)" "are incompatible"
#guard rejects "declare void @f(ptr byval(i32) inreg)" "are incompatible"
#guard wfOk "declare void @f(ptr sret(i32) inreg)"
#guard rejects "declare void @f(ptr sret(i32), ptr sret(i32))" "multiple 'sret'"
#guard rejects "declare void @f(i32, i32, ptr sret(i32))" "not on first or second"
#guard wfOk "declare void @f(i32 inreg, ptr sret(i32))"
#guard rejects "declare i32 @f(ptr sret(i32))" "must return void"
#guard rejects "declare i32 @f(i32 returned, i32 returned)" "attribute returned"
#guard rejects "declare void @f(ptr nest, ptr nest)" "attribute nest"
#guard rejects "declare void @f(ptr swiftself, ptr swiftself)" "multiple 'swiftself'"
#guard rejects "declare void @f(ptr swiftasync, ptr swiftasync)" "multiple 'swiftasync'"
#guard rejects "declare void @f(i32 zeroext signext)" "'zeroext and signext'"
#guard rejects "declare void @f(i32 immarg)" "immarg attribute only applies to intrinsics"
#guard rejects "declare void @f() noinline alwaysinline" "'noinline and alwaysinline'"
#guard rejects "declare void @f() optnone" "'optnone' requires 'noinline'"
#guard rejects "declare void @f() noinline optnone optsize" "'optsize and optnone'"
#guard rejects "declare void @f() optdebug minsize" "'minsize and optdebug'"
#guard rejects "declare void @f() sanitize_realtime sanitize_realtime_blocking" "sanitize_realtime"
#guard rejects "declare ptr @f(ptr) allocsize(0)" "must refer to an integer parameter"
#guard rejects "declare ptr @f(i64) allocsize(1)" "out of bounds"
#guard rejects "declare void @f(ptr) allockind(\"free,zeroed\")" "doesn't allow"
#guard rejects "declare ptr @f(i64) allockind(\"alloc,zeroed,uninitialized\")" "both zeroed"
#guard rejects "declare ptr @f(i64) allockind(\"zeroed\")" "exactly one of alloc"
#guard rejects "declare void @f() builtin" "'builtin' attribute not valid on function"
#guard rejects "declare void @f() jumptable" "requires 'unnamed_addr'"
#guard rejects "declare i32 @__gxx_personality_v0(...)
declare void @f() personality ptr @__gxx_personality_v0" "shouldn't have a personality"
-- `"modular-format"`: five fields, indices within the parameters (one more for `...`).
#guard rejects "declare void @f(i32, ...) \"modular-format\"=\"printf,1,2,m\"" "at least 5 arguments"
#guard rejects "declare void @f(i32, ...) \"modular-format\"=\"printf,x,2,m,i\""
  "format string index is not an integer"
#guard rejects "declare void @f(i32, ...) \"modular-format\"=\"printf,0,2,m,i\""
  "must be greater than 0"
#guard rejects "declare void @f(i32) \"modular-format\"=\"printf,2,1,m,i\""
  "format string index is out of bounds"
#guard rejects "declare void @f(i32, ...) \"modular-format\"=\"printf,1,3,m,i\""
  "first arg index is out of bounds"
#guard rejects "declare void @f(i32, ...) \"modular-format\"=\"printf,1,2,,i\""
  "function name cannot be empty"
#guard rejects "declare void @f(i32, ...) \"modular-format\"=\"printf,1,2,m,\""
  "implementation name cannot be empty"
#guard rejects "declare void @f(i32, ...) \"modular-format\"=\"printf,1,foo,m,i\""
  "first arg index is not an integer"
#guard wfOk "declare void @f(i32, ...) \"modular-format\"=\"printf,1,2,m,i\""
#guard wfOk "declare void @f(i32) \"modular-format\"=\"printf,1,0,m,i\""
-- At call sites.
def callAttr (decl call : String) : String := s!"{decl}
define void @g(ptr %p) \{
  {call}
  ret void
}"
#guard rejects (callAttr "" "%r = call ptr %p(ptr sret(i32) returned %p)") "'sret and returned'"
#guard rejects (callAttr "declare i32 @f(i32, i32)"
  "%r = call i32 @f(i32 returned 1, i32 returned 2)") "attribute returned"
#guard rejects (callAttr "declare void @f(ptr, ptr)" "call void @f(ptr nest %p, ptr nest %p)")
  "attribute nest"
#guard rejects (callAttr "declare void @f(i32)" "call void @f(i32 immarg 1)") "immarg"
#guard rejects (callAttr "declare void @f(...)" "call void (...) @f(ptr sret(i32) %p)")
  "vararg call arguments"
#guard rejects (callAttr "declare void @f()" "call void @f() speculatable") "speculatable"
#guard wfOk (callAttr "declare void @f(ptr)" "call void @f(ptr readonly %p)")
-- `"modular-format"` on a call site, against the call's function type.
#guard rejects (callAttr "declare void @f(i32, ...)"
  "call void (i32, ...) @f(i32 1) \"modular-format\"=\"printf,1,2,m\"") "at least 5 arguments"
-- An intrinsic's declaration has the attributes of LLVM's table, not the written ones; a call
-- site's `immarg` and `speculatable` are checked against the table.
#guard wfOk "declare void @llvm.memcpy.p0.p0.i64(ptr readonly writeonly, ptr, i64, i1)"
#guard wfOk "declare i32 @llvm.smax.i32(i32 zeroext signext, i32) noinline alwaysinline optnone"
#guard wfOk "declare i32 @llvm.smax.i32(i32 returned, i32 returned) jumptable"
#guard wfOk "declare void @llvm.memset.p0.i64(ptr writable, i8, i64, i1 immarg noundef) \
  memory(read)"
#guard rejects "declare i32 @llvm.smax.i32(i32, i32) builtin" "'builtin' attribute not valid"
#guard wfOk (callAttr "declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)"
  "call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr %p, i64 1, i1 immarg false)")
#guard rejects (callAttr "declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)"
  "call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr %p, i64 immarg 1, i1 false)")
  "immarg may not apply only to call sites"
#guard !(rejects (callAttr "declare i32 @llvm.smax.i32(i32, i32)"
  "%r = call i32 @llvm.smax.i32(i32 1, i32 2) speculatable") "speculatable attribute may not")
#guard rejects (callAttr "declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)"
  "call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr %p, i64 1, i1 false) speculatable")
  "speculatable attribute may not apply to call sites"

/-! ## Calling conventions -/

#guard rejects "
define amdgpu_kernel void @k() {
  ret void
}
define void @g() {
  call amdgpu_kernel void @k()
  ret void
}" "calling convention does not permit calls"
#guard rejects "declare amdgpu_kernel i32 @k()" "requires void return type"
#guard rejects "declare amdgpu_cs void @k(ptr sret(i32))" "does not allow sret"
#guard rejects "declare amdgpu_cs void @k(ptr byval(i32))" "disallows byval"
#guard rejects "declare fastcc void @f(...)" "does not support varargs"
#guard rejects "declare amdgpu_gfx_whole_wave void @f(i32)" "first argument to be i1"
#guard rejects "declare amdgpu_gfx_whole_wave void @f(i1 inreg)" "to not be inreg"
#guard rejects "declare x86_intrcc void @f(ptr)" "requires byval"
#guard rejects "declare cc 4294967296 void @f()" "32-bit integer"
#guard wfOk "declare fastcc void @f(i32)"
-- `musttail`: the caller's and the callee's ABI attributes agree.
#guard rejects "
declare void @g(ptr byval(i32))
define void @f(ptr %p) {
  musttail call void @g(ptr byval(i32) %p)
  ret void
}" "mismatched ABI impacting function attributes"
#guard rejects "
declare tailcc i32 @g(i32 inreg)
define tailcc i32 @f(i32 inreg %x) {
  %r = musttail call tailcc i32 @g(i32 inreg %x)
  ret i32 %r
}" "inreg attribute not allowed in tailcc musttail"
#guard wfOk "
declare void @g(ptr)
define void @f(ptr %p) {
  musttail call void @g(ptr %p)
  ret void
}"
-- A named type that is not a struct is its definition (`%A = type [8 x i8]`); a named struct is
-- not the literal struct of its fields.
#guard wfOk "
%A = type [8 x i8]
declare void @g(ptr byval([8 x i8]))
define void @f(ptr byval(%A) %p) {
  musttail call void @g(ptr byval([8 x i8]) %p)
  ret void
}"
#guard rejects "
%S = type { i32 }
declare void @g(ptr byval({ i32 }))
define void @f(ptr byval(%S) %p) {
  musttail call void @g(ptr byval({ i32 }) %p)
  ret void
}" "mismatched ABI impacting function attributes"

/-! ## Aliases, linkages, names, metadata, types -/

#guard rejects "@g = external global i32
@a = alias i32, ptr @g" "Alias must point to a definition"
#guard rejects "@g = external global i32
@a = alias i8, getelementptr (i8, ptr @g, i64 1)" "Alias must point to a definition"
#guard rejects "@a = alias i32, ptr @b
@b = alias i32, ptr @a" "Aliases cannot form a cycle"
#guard rejects "@g = global i32 1
@b = weak alias i32, ptr @g
@a = alias i32, ptr @b" "interposable alias"
#guard rejects "@g = global i32 1
@a = available_externally alias i32, ptr @g" "available_externally alias must point"
#guard rejects "@a = alias i32, ptr null" "GlobalValue or ConstantExpr"
#guard rejects "@a = alias i32, i32 0" "pointer type"
-- The aliasee as `LLParser` folds it: `null` is neither a global value nor a constant expression.
#guard rejects "@a = alias i32, inttoptr (i64 0 to ptr)" "GlobalValue or ConstantExpr"
#guard rejects "@a = alias i8, getelementptr (i8, ptr null, i64 0)" "GlobalValue or ConstantExpr"
#guard rejects "@a = alias i32, inttoptr (i64 ptrtoint (ptr null to i64) to ptr)"
  "GlobalValue or ConstantExpr"
#guard wfOk "@a = alias i32, inttoptr (i64 4 to ptr)"
#guard wfOk "@a = alias i8, getelementptr (i8, ptr null, i64 1)"
#guard wfOk "@g = global i32 0
@a = alias i8, getelementptr (i8, ptr @g, i64 0)"
#guard wfOk "@g = global i32 1
@b = alias i32, ptr @g
@a = alias i32, ptr @b"
-- An aliasee that reaches one alias twice through its operands: no cycle.
#guard wfOk "@g = global [4 x i8] zeroinitializer
@b = alias i8, ptr @g
@a = alias i8, getelementptr (i8, ptr @b, i64 ptrtoint (ptr @b to i64))"
-- The walk stops at an ifunc: a `weak` ifunc is not an interposable alias.
#guard !(rejects "define ptr @r() {
  ret ptr null
}
@i = weak ifunc void (), ptr @r
@a = alias void (), ptr @i" "interposable alias")
-- Constants that no definition uses are checked too: in metadata, in unused aliases.
#guard rejects "!llvm.foo = !{!0}
!0 = !{float 0x7FF0000000000001}" "invalid for type float"
#guard rejects "@s = global {i32, i32} zeroinitializer
@a = alias i32, getelementptr ({i32, i32}, ptr @s, i64 0, i64 1)" "invalid getelementptr indices"
#guard wfOk "@s = global {i32, i32} zeroinitializer
@a = alias i32, getelementptr ({i32, i32}, ptr @s, i64 0, i32 1)
declare void @llvm.trap()
!llvm.foo = !{!0}
!0 = !{ptr @llvm.trap, i32 0, ptr getelementptr ({i32, i32}, ptr @s, i64 0, i32 1)}"
#guard rejects "@g = appending global i32 7" "Only global arrays can have appending linkage"
-- Valid IR, but `unsupported`: the program's array may hold other modules' elements.
#guard rejects "@g = appending global [1 x i32] [i32 7]" "unsupported appending linkage of global"
#guard rejects "@g = external dso_local dllimport global i32" "DLL-StorageClass mismatch"
#guard rejects "!llvm.foo = !{!5}" "use of undefined metadata '!5'"
#guard rejects "!llvm.foo = !{!0}
!0 = !{!7}" "use of undefined metadata '!7'"
#guard rejects s!"define void @f() \{
entry:
  br label %{"".pushn 'v' 1025}
{"".pushn 'v' 1025}:
  ret void
}" "name is too long"
#guard wfOk s!"define void @f() \{
entry:
  br label %{"".pushn 'v' 1024}
{"".pushn 'v' 1024}:
  ret void
}"
#guard rejects "declare void @f(label*)" "basic block pointers are invalid"
#guard rejects "declare void @f(metadata*)" "pointer to this type is invalid"
#guard rejects "declare void @f(token*)" "pointer to this type is invalid"
#guard rejects "@g = external global <4294967296 x i8>" "size too large for vector"
#guard rejects "declare i32 @llvm.umax.i32(i32, i64)" "a type its intrinsic does not have"
-- The old forms that LLVM upgrades: accepted declared; a call is unsupported.
#guard wfOk "declare void @llvm.lifetime.start.p0(i64, ptr)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i32, i1)
declare i64 @llvm.objectsize.i64.p0(ptr, i1)
declare i32 @llvm.ctlz.i32(i32)"
#guard rejects "declare void @llvm.lifetime.start.p0(i64, ptr)
define void @f() {
  %p = alloca i8
  call void @llvm.lifetime.start.p0(i64 1, ptr %p)
  ret void
}" "unsupported call of @llvm.lifetime.start.p0 at the type of its old form"
#guard rejects "define void @f(ptr byval([2147483648 x i16])) {
  ret void
}" "huge 'byval' arguments"
#guard wfOk "define void @f(ptr byval([2147483647 x i16])) {
  ret void
}"
#guard rejects "declare void @bar(<2147483648 x float>)
define void @foo(<2147483648 x float> %vec) {
  call void @bar(<2147483648 x float> %vec)
  ret void
}" "Incorrect alignment of argument passed"

/-! ## The module flag `require-logical-pointer`

"Using a normal `getelementptr` or `alloca` is illegal" (`LangRef c46feed:9906-9911`): the
instructions are rejected as LLVM 23.1.6's verifier rejects them, in unreachable code too; a
`getelementptr` constant expression, which the verifier does not check, is `unsupported`. The flag
at `0` is off, as LLVM reads it. -/

/-- A module with the flag at `v`, then `body`. -/
def logical (v body : String) : String :=
  s!"!llvm.module.flags = !\{!0}\n!0 = !\{i32 1, !\"require-logical-pointer\", {v}}\n{body}"

def gepBody : String := "define i32 @f(ptr %p) {\n  %q = getelementptr i32, ptr %p, i64 1\n  \
  %v = load i32, ptr %q\n  ret i32 %v\n}\n"
def allocaBody : String := "define i32 @f() {\n  %a = alloca i32\n  store i32 1, ptr %a\n  \
  %v = load i32, ptr %a\n  ret i32 %v\n}\n"
def deadGepBody : String := "define i32 @f(ptr %p) {\n  ret i32 0\ndead:\n  \
  %q = getelementptr i32, ptr %p, i64 1\n  ret i32 1\n}\n"
def constGepBody : String := "@g = global [2 x i32] zeroinitializer\ndefine i32 @f() {\n  \
  %v = load i32, ptr getelementptr ([2 x i32], ptr @g, i64 0, i64 1)\n  ret i32 %v\n}\n"
def plainBody : String := "@g = global i32 0\ndefine i32 @f() {\n  %v = load i32, ptr @g\n  \
  ret i32 %v\n}\n"

#guard rejects (logical "i32 1" gepBody) "Non-logical getelementptr disallowed for this module."
#guard rejects (logical "i32 1" allocaBody) "Non-logical alloca disallowed for this module."
#guard rejects (logical "i32 1" deadGepBody) "Non-logical getelementptr disallowed"
#guard rejects (logical "i32 1" constGepBody) "unsupported getelementptr constant expression"
-- Another value than an integer: read as set.
#guard rejects (logical "!\"yes\"" allocaBody) "Non-logical alloca disallowed"
-- Without either, or with the flag at 0, or without the flag: accepted.
#guard wfOk (logical "i32 1" plainBody)
#guard [gepBody, allocaBody, deadGepBody, constGepBody].all fun b =>
  wfOk (logical "i32 0" b) && wfOk b

end LLVM2Lean.Tests.Frontend.Elab.Checker
