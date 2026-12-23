import LLVM2Lean.Tests.Frontend.Elab.Basic

/-!
# Elaboration of the floating-point instructions

(docs: floating point, "Floating-point instructions")

What the front end accepts (scalar IEEE arithmetic, `fneg`, `fcmp`, the conversions, the value
flags, `contract` (its patterns: `LLVM2Lean/Tests/Frontend/Elab/Contract.lean`), `nofpclass`,
`llvm.fma`/`llvm.fmuladd`) and what it rejects as `unsupported`: the other rewrite flags and
`fast`, `x86_fp80` arithmetic, vectors, fast-math flags on `select`/`phi`/`call`, in a
function with floating-point math (an `atomicrmw fadd` or `fsub` alone included) a non-IEEE
`denormal_fpenv` and `strictfp`, and, in a module with floating-point math, a loop with vectorize
hints. Then the FP literals' bit patterns.
-/

namespace LLVM2Lean.Tests.Frontend.Elab.FloatInst

open LLVM2Lean FVM LLVM2Lean.Frontend LLVM2Lean.IR LLVM2Lean.Tests.Frontend.Elab

def wrapF (body : String) (attrs : String := "") (trailer : String := "") : String :=
  "define double @f(double %d, float %s, i32 %a, x86_fp80 %l, <2 x double> %v, i1 %c) " ++ attrs ++
    " {\n" ++ body ++ "\n  ret double %d\n}\n" ++ trailer

/-- The first instruction of `@f`'s entry block. -/
def inst0 (s : String) : Option Inst :=
  ((elab! s).funcs[0]?.bind (·.blocks[0]?)).bind (·.insts[0]?)

/-! ## Accepted -/

#guard wfOk (wrapF "  %x = fadd double %d, 1.000000e+00")
#guard wfOk (wrapF "  %x = frem nnan ninf nsz float %s, %s")
#guard wfOk (wrapF "  %x = fneg double %d")
#guard wfOk (wrapF "  %x = fneg x86_fp80 %l")
#guard wfOk (wrapF "  %x = fcmp nnan ult double %d, %d")
#guard wfOk (wrapF "  %x = fcmp nsz contract arcp afn olt double %d, %d")
#guard wfOk (wrapF "  %x = fadd contract double %d, %d")
#guard wfOk (wrapF "  %x = fptrunc nnan double %d to float")
#guard wfOk (wrapF "  %x = fpext float %s to double")
#guard wfOk (wrapF "  %x = fptosi double %d to i64")
#guard wfOk (wrapF "  %x = uitofp nneg i32 %a to half")
#guard wfOk (wrapF "  %x = sitofp ninf i32 %a to bfloat")
#guard wfOk (wrapF "  %x = call double @llvm.fmuladd.f64(double %d, double %d, double %d)" ""
  "declare double @llvm.fmuladd.f64(double, double, double)")
#guard wfOk (wrapF "  %x = call float @llvm.fma.f32(float %s, float %s, float %s)" ""
  "declare float @llvm.fma.f32(float, float, float)")
#guard wfOk "define nofpclass(nan inf) double @f(double nofpclass(zero) %d) {\n  ret double %d\n}"
#guard wfOk (wrapF "  %x = load double, ptr null, !nofpclass !0" "" "!0 = !{i32 3}")
-- The syntax: operands at the declared format, flags kept.
#guard match inst0 (wrapF "  %x = fsub nsz double %d, 1.000000e+00") with
  | some (.fbin op fl .double (.loc 0) (.const _) []) => op == .fsub && fl == { nsz := true }
  | _ => false
#guard match inst0 (wrapF "  %x = fcmp uno double %d, %d") with
  | some (.fcmp p fl .double (.loc 0) (.loc 0)) => p == .uno && fl == {}
  | _ => false
#guard match inst0 (wrapF "  %x = uitofp nneg i32 %a to float") with
  | some (.fcast op fl true (.int 32) (.fp .float) (.loc 2)) => op == .uitofp && fl == {}
  | _ => false
#guard match (elab! "define nofpclass(nan zero) double @f() {\n  ret double 1.0\n}").funcs[0]? with
  | some fn => fn.retAttrs.nofpclass == some (.double, 0b0001100011)
  | none => false
-- `denormal_fpenv` without floating-point math, and all-IEEE with it.
#guard wfOk (wrapF "  %x = fneg double %d" "denormal_fpenv(preservesign)")
#guard wfOk (wrapF "  %x = fadd double %d, %d" "denormal_fpenv(ieee|ieee, float: ieee)")
#guard wfOk (wrapF "  %x = fneg double %d" "strictfp")

/-! ## Rejected as `unsupported` -/

#guard rejects (wrapF "  %x = fadd fast double %d, %d") "unsupported fast-math flag fast"
#guard rejects (wrapF "  %x = fmul reassoc double %d, %d") "unsupported fast-math flag reassoc"
#guard rejects (wrapF "  %x = fdiv arcp double %d, %d") "unsupported fast-math flag arcp"
#guard rejects (wrapF "  %x = fptrunc afn double %d to float") "unsupported fast-math flag afn"
#guard rejects (wrapF "  %x = fcmp fast olt double %d, %d") "unsupported fast-math flag fast"
#guard rejects (wrapF "  %x = fcmp reassoc olt double %d, %d") "unsupported fast-math flag reassoc"
#guard rejects (wrapF "  %x = fadd x86_fp80 %l, %l")
  "unsupported floating-point arithmetic on x86_fp80"
#guard rejects (wrapF "  %x = fcmp olt x86_fp80 %l, %l") "unsupported fcmp on x86_fp80"
#guard rejects (wrapF "  %x = fpext double %d to x86_fp80") "unsupported fpext of x86_fp80"
#guard rejects (wrapF "  %x = fneg nnan x86_fp80 %l") "unsupported fast-math flags on fneg"
#guard rejects (wrapF "  %x = fadd <2 x double> %v, %v") "vectors are out of scope"
#guard rejects (wrapF "  %x = fcmp olt <2 x double> %v, %v") "vectors are out of scope"
#guard rejects (wrapF "  %x = select nnan i1 %c, double %d, double %d")
  "unsupported fast-math flags on select"
#guard rejects (wrapF "  %x = call nnan double @llvm.fabs.f64(double %d)" ""
  "declare double @llvm.fabs.f64(double)") "unsupported fast-math flags on a call"
#guard rejects (wrapF "  %x = fadd double %d, %d" "denormal_fpenv(preservesign)")
  "unsupported denormal_fpenv(preservesign)"
#guard rejects (wrapF "  %x = fadd double %d, %d" "denormal_fpenv(ieee, float: dynamic)")
  "unsupported denormal_fpenv"
#guard rejects (wrapF "  %x = fadd double %d, %d" "strictfp") "unsupported strictfp"
-- `llvm.sqrt` and the round-to-integral intrinsics are floating-point math too (`instFpMath`).
#guard wfOk (wrapF "  %x = call double @llvm.floor.f64(double %d)" ""
  "declare double @llvm.floor.f64(double)")
#guard rejects (wrapF "  %x = call double @llvm.sqrt.f64(double %d)" "strictfp"
  "declare double @llvm.sqrt.f64(double)") "unsupported strictfp"
#guard rejects (wrapF "  %x = call double @llvm.floor.f64(double %d)" "denormal_fpenv(preservesign)"
  "declare double @llvm.floor.f64(double)") "unsupported denormal_fpenv(preservesign)"
-- An `atomicrmw fadd` or `fsub` is floating-point math on its own (`LangRef c46feed:12821-12822`):
-- the function's denormal mode acts on it. `atomicrmw xchg` of a `double` moves bits only.
def wrapRmw (body attrs : String) : String :=
  "define double @f(ptr %p, double %d) " ++ attrs ++ " {\n" ++ body ++ "\n  ret double %d\n}\n"
#guard rejects (wrapRmw "  %x = atomicrmw fadd ptr %p, double %d seq_cst"
  "denormal_fpenv(preservesign)") "unsupported denormal_fpenv(preservesign)"
#guard rejects (wrapRmw "  %x = atomicrmw fsub ptr %p, float 1.0 monotonic"
  "denormal_fpenv(ieee, float: positivezero)") "unsupported denormal_fpenv"
#guard rejects (wrapRmw "  %x = atomicrmw fadd ptr %p, double %d seq_cst" "strictfp")
  "unsupported strictfp"
#guard rejects (wrapRmw "  %x = atomicrmw fsub ptr %p, double %d acquire" "strictfp")
  "unsupported strictfp"
#guard wfOk (wrapRmw "  %x = atomicrmw fadd ptr %p, double %d seq_cst"
  "denormal_fpenv(ieee|ieee)")
#guard wfOk (wrapRmw "  %x = atomicrmw xchg ptr %p, double %d seq_cst"
  "denormal_fpenv(preservesign) strictfp")
-- The legacy string spelling of the denormal mode, which LLVM 23 upgrades through bitcode only:
-- rejected unless IEEE, with floating-point math, inline or in a group.
#guard rejects (wrapF "  %x = fadd double %d, %d"
  "\"denormal-fp-math\"=\"preserve-sign,preserve-sign\"") "unsupported \"denormal-fp-math\""
#guard rejects (wrapF "  %x = fcmp olt float %s, %s" "#0"
  "attributes #0 = { \"denormal-fp-math-f32\"=\"dynamic,dynamic\" }")
  "unsupported \"denormal-fp-math-f32\""
#guard rejects (wrapRmw "  %x = atomicrmw fadd ptr %p, double %d seq_cst"
  "\"denormal-fp-math\"=\"positive-zero\"") "unsupported \"denormal-fp-math\""
#guard rejects (wrapF "  %x = fadd double %d, %d" "\"denormal-fp-math\"=\"\"")
  "unsupported \"denormal-fp-math\""
#guard wfOk (wrapF "  %x = fadd double %d, %d" "\"denormal-fp-math\"=\"ieee,ieee\"")
#guard wfOk (wrapF "  %x = fadd double %d, %d" "\"denormal-fp-math-f32\"=\"ieee\"")
#guard wfOk (wrapF "  %x = fneg double %d" "\"denormal-fp-math\"=\"preserve-sign,preserve-sign\"")
#guard rejects "define double @f(double %d) {
entry:
  br label %l
l:
  %s = phi double [ 0.0, %entry ], [ %t, %l ]
  %t = fadd double %s, %d
  %c = fcmp olt double %t, 1.0e3
  br i1 %c, label %l, label %e, !llvm.loop !0
e:
  ret double %t
}
!0 = distinct !{!0, !1}
!1 = !{!\"llvm.loop.vectorize.width\", i32 4}" "let LLVM reorder floating-point reductions"
#guard wfOk "define double @f(double %d) {
entry:
  br label %l
l:
  %s = phi double [ 0.0, %entry ], [ %t, %l ]
  %t = fadd double %s, %d
  %c = fcmp olt double %t, 1.0e3
  br i1 %c, label %l, label %e, !llvm.loop !0
e:
  ret double %t
}
!0 = distinct !{!0, !1}
!1 = !{!\"llvm.loop.vectorize.width\", i32 1}"
-- Hints in a followup property (Clang's `#pragma clang loop distribute(enable)
-- vectorize(enable)`), also nested; a followup without a reordering hint, and a cyclic one, are
-- accepted.
def hintLoop (md : String) : String := "define double @f(double %d) {
entry:
  br label %l
l:
  %s = phi double [ 0.0, %entry ], [ %t, %l ]
  %t = fadd double %s, %d
  %c = fcmp olt double %t, 1.0e3
  br i1 %c, label %l, label %e, !llvm.loop !0
e:
  ret double %t
}
" ++ md
#guard rejects (hintLoop "!0 = distinct !{!0, !1, !2}
!1 = !{!\"llvm.loop.distribute.enable\", i1 true}
!2 = !{!\"llvm.loop.distribute.followup_all\", !3, !4}
!3 = !{!\"llvm.loop.mustprogress\"}
!4 = !{!\"llvm.loop.vectorize.enable\", i1 true}") "let LLVM reorder floating-point reductions"
#guard rejects (hintLoop "!0 = distinct !{!0, !1}
!1 = !{!\"llvm.loop.distribute.followup_coincident\", !2}
!2 = !{!\"llvm.loop.unroll.followup_all\", !3}
!3 = !{!\"llvm.loop.vectorize.width\", i32 4}") "let LLVM reorder floating-point reductions"
#guard wfOk (hintLoop "!0 = distinct !{!0, !1}
!1 = !{!\"llvm.loop.distribute.followup_all\", !2}
!2 = !{!\"llvm.loop.vectorize.width\", i32 1}")
#guard wfOk (hintLoop "!0 = distinct !{!0, !1}
!1 = distinct !{!\"llvm.loop.distribute.followup_all\", !1}")
-- A hinted loop with no floating-point math of its own, in a module with some: LLVM inlines the
-- callee's `fadd` into the loop and reorders it. Without floating-point math in the module, the
-- hint is kept.
def hintedCall (callee : String) : String := "define internal double @add(double %x, double %y) {
" ++ callee ++ "
}
define double @sum(ptr %p, i64 %n) {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %i1, %loop ]
  %s = phi double [ 0.0, %entry ], [ %s1, %loop ]
  %q = getelementptr inbounds double, ptr %p, i64 %i
  %x = load double, ptr %q, align 8
  %s1 = call double @add(double %s, double %x)
  %i1 = add nuw nsw i64 %i, 1
  %c = icmp ult i64 %i1, %n
  br i1 %c, label %loop, label %exit, !llvm.loop !0
exit:
  ret double %s1
}
!0 = distinct !{!0, !1}
!1 = !{!\"llvm.loop.vectorize.enable\", i1 true}"
#guard rejects (hintedCall "  %r = fadd double %x, %y\n  ret double %r")
  "function @sum: unsupported loop whose hints"
#guard wfOk (hintedCall "  ret double %x")
#guard rejects "define nofpclass(nan) [2 x double] @f() {\n  ret [2 x double] zeroinitializer\n}"
  "unsupported nofpclass on an aggregate"
-- A vector `llvm.fma`/`llvm.fmuladd` declaration is valid IR (`llvm_anyfloat_ty`), accepted
-- unused; a call of it is `unsupported`.
#guard wfOk "declare <2 x double> @llvm.fma.v2f64(<2 x double>, <2 x double>, <2 x double>)
declare <4 x float> @llvm.fmuladd.v4f32(<4 x float>, <4 x float>, <4 x float>)
define i32 @main() {\n  ret i32 0\n}"
#guard rejects (wrapF "  %x = call <2 x double> @llvm.fmuladd.v2f64(<2 x double> %v, \
    <2 x double> %v, <2 x double> %v)" ""
  "declare <2 x double> @llvm.fmuladd.v2f64(<2 x double>, <2 x double>, <2 x double>)")
  "unsupported call of @llvm.fmuladd.v2f64 on vectors"
#guard rejects "declare <2 x double> @llvm.fma.v2f64(<2 x double>, <2 x double>)
define i32 @main() {\n  ret i32 0\n}" "a type its intrinsic does not have"
#guard rejects "declare <2 x double> @llvm.fma.v2f64(<2 x double>, <2 x double>, <2 x float>)
define i32 @main() {\n  ret i32 0\n}" "a type its intrinsic does not have"
#guard rejects (wrapF "  %x = call double @llvm.fma.f64(double %d, double %d, double %d)" ""
  "declare double @llvm.fma.f64(double, double, double)" |>.replace "%x = call double"
  "%x = call fast double") "unsupported fast-math flags on a call"

/-- The bits of an FP literal (`FpLit.bits`). -/
def litBits (t : FTy) (spelling : String) : Except String Nat :=
  LLVM2Lean.Frontend.Elab.FpLit.bits t spelling

/-! ## NaN literals with a payload (`LangRef c46feed:5255-5262`, as `APFloat::makeNaN`) -/

#guard (litBits .double "+nan(0x1)").toOption == some 0x7FF8000000000001
#guard (litBits .double "-nan(0x0)").toOption == some 0xFFF8000000000000
#guard (litBits .double "+snan(0x1)").toOption == some 0x7FF0000000000001
-- A signalling NaN with no payload bit left gets the bit below the quiet bit.
#guard (litBits .double "+snan(0x0)").toOption == some 0x7FF4000000000000
#guard (litBits .float "+nan(0x1)").toOption == some 0x7FC00001
#guard (litBits .half "-snan(0x3)").toOption == some 0xFC03
-- `x86_fp80` carries the explicit integer bit.
#guard (litBits .x86_fp80 "+nan(0x1)").toOption == some 0x7FFFC000000000000001
#guard (litBits .double "+nan(0x1").toOption.isNone
-- A payload that is not hexadecimal: LLVM's lexer lets it through and its parser has undefined
-- behaviour, so it is `unsupported`.
#guard ["+nan(0x)", "+snan(0x)", "+nan(0x1g)", "+nan(0x 1)"].all fun l =>
  match litBits .double l with
  | .error e => e.startsWith "unsupported NaN payload"
  | .ok _ => false
#guard rejects (wrapF "  %x = fadd double %d, +nan(0x1g)") "instruction %x: unsupported NaN payload"

/-! ## Hexadecimal patterns (`LLLexer::Lex0x`; each value checked against `opt` 23.1.3) -/

-- Short patterns are padded as LLVM pads them: `0x`, `0xH`, `0xR` on the left; `0xK` fills the
-- high 16 bits first; `0xL` with fewer than 16 digits is the high 64 bits.
#guard (litBits .half "0xH3C").toOption == some 0x3C
#guard (litBits .half "0xH0003C").toOption == some 0x3C
#guard (litBits .bfloat "0xR3F").toOption == some 0x3F
#guard (litBits .double "0x3FF").toOption == some 0x3FF
#guard (litBits .double "0x00003FF0000000000000").toOption == some 0x3FF0000000000000
#guard (litBits .float "0x3FF0000000000000").toOption == some 0x3F800000
#guard (litBits .x86_fp80 "0xK3FFF8").toOption == some 0x3FFF0000000000000008
#guard (litBits .x86_fp80 "0xK1").toOption == some 0x00010000000000000000
#guard (litBits .fp128 "0xL1").toOption == some (2 ^ 64)
#guard (litBits .fp128 "0xL00000000000000011").toOption == some (2 ^ 64 + 1)
-- Digits beyond the pattern: LLVM keeps the token (its lexer's diagnostic is lost), with
-- `HexIntToVal`'s overflow test.
#guard (litBits .double "0x10000000000000000").toOption == some 0
#guard (litBits .double "0x1FFFFFFFFFFFFFFFF").toOption == some 0xFFFFFFFFFFFFFFFF
#guard (litBits .x86_fp80 "0xK3FFF800000000000000000").toOption == some 0x3FFF8000000000000000
#guard (litBits .fp128 "0xL000000000000000100000000000000001").toOption == some 1
-- Errors LLVM reports too.
#guard (litBits .half "0xH13C00").toOption.isNone
#guard (litBits .float "0x3FF").toOption.isNone
-- `f0x` needs exactly the type's width in digits (`LangRef c46feed:5263-5267`).
#guard (litBits .double "f0x3FF0000000000000").toOption == some 0x3FF0000000000000
#guard (litBits .half "f0x3C00").toOption == some 0x3C00
#guard (litBits .x86_fp80 "f0x3FFF8000000000000000").toOption == some 0x3FFF8000000000000000
#guard (litBits .double "f0x3FF").toOption.isNone
#guard (litBits .double "f0x00003FF0000000000000").toOption.isNone
#guard (litBits .float "f0x3F80000").toOption.isNone

/-! ## Invalid IR -/

#guard rejects (wrapF "  %x = fadd i32 %a, %a") "invalid operand type"
#guard rejects (wrapF "  %x = fptrunc float %s to double") "invalid cast opcode"
#guard rejects (wrapF "  %x = load i32, ptr null, !nofpclass !0" "" "!0 = !{i32 3}")
  "nofpclass on a value that is not floating-point"
#guard rejects (wrapF "  %x = load double, ptr null, !nofpclass !0" "" "!0 = !{i32 0}")
  "at least one test bit"

end LLVM2Lean.Tests.Frontend.Elab.FloatInst
