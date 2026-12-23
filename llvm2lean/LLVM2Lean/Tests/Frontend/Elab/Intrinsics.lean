import LLVM2Lean.Tests.Frontend.Elab.Basic

/-!
# Tests of intrinsic names (`Frontend/Elab/Intrinsics.lean`)

The name of an overloaded intrinsic is its base name followed by the manglings of the overloaded
types (`Intrinsic::getName`); the expected names below are those `llvm-as` 23.1.5 gives the calls.
As LLVM 23 reads and verifies a module:
* an undeclared intrinsic takes any suffix, its parser declaring it at the call's type: a bare
  `@llvm.sqrt` and a suffix of other types are accepted;
* a call of a declared intrinsic at a type other than the declaration's is invalid IR ("Intrinsic
  called with incompatible signature"), whatever the name;
* a call at the type of a declaration whose name is not that type's mangling is `unsupported`:
  LLVM renames the declaration while reading the module, and the elaborator does not;
* a suffix on an intrinsic that is not overloaded: undeclared, LLVM 23.1.6 rejects the name
  ("unknown intrinsic"), and so does the front end, in unreachable code too; declared, it reads an
  unknown `llvm.*` function, `unsupported`;
* an undeclared name the front end does not know is `unsupported`; in unreachable code the module
  is, since LLVM rejects the name unless its table has it ("unknown intrinsic");
* debug records together with calls of `llvm.dbg.value` (`declare`, `assign`) are invalid IR.
One family per overload shape: a declared call accepted, and one at another type rejected.
-/

namespace LLVM2Lean.Tests.Frontend.Elab.Intrinsics

open LLVM2Lean FVM LLVM2Lean.Frontend LLVM2Lean.Frontend.Elab LLVM2Lean.IR LLVM2Lean.Tests.Frontend.Elab

/-! ## The mangled names, against `llvm-as` -/

/-- The mangled name of base `base` (intrinsic `i`) at parameters `ps` and result `r`. -/
def mangled (base : String) (i : IR.Intrinsic) (ps : List IR.Ty) (r : IR.Ty) : String :=
  (mangledIntrinsicName? base i { params := ps, ret := r }).getD ""

#guard mangled "llvm.lifetime.start" .lifetimeStart [.ptr] .void == "llvm.lifetime.start.p0"
#guard mangled "llvm.memcpy" .memcpy [.ptr, .ptr, .int 64, .int 1] .void ==
  "llvm.memcpy.p0.p0.i64"
#guard mangled "llvm.memcpy.inline" .memcpyInline [.ptr, .ptr, .int 32, .int 1] .void ==
  "llvm.memcpy.inline.p0.p0.i32"
#guard mangled "llvm.memset" .memset [.ptr, .int 8, .int 64, .int 1] .void == "llvm.memset.p0.i64"
#guard mangled "llvm.memset.inline" .memset [.ptr, .int 8, .int 64, .int 1] .void ==
  "llvm.memset.inline.p0.i64"
#guard mangled "llvm.stacksave" .stacksave [] .ptr == "llvm.stacksave.p0"
#guard mangled "llvm.stackrestore" .stackrestore [.ptr] .void == "llvm.stackrestore.p0"
#guard mangled "llvm.objectsize" .objectsize [.ptr, .int 1, .int 1, .int 1] (.int 64) ==
  "llvm.objectsize.i64.p0"
#guard mangled "llvm.ucmp" .ucmp [.int 32, .int 32] (.int 8) == "llvm.ucmp.i8.i32"
#guard mangled "llvm.scmp" .scmp [.vec 4 (.int 32), .vec 4 (.int 32)] (.vec 4 (.int 2)) ==
  "llvm.scmp.v4i2.v4i32"
#guard mangled "llvm.sadd.with.overflow" .saddWithOverflow [.int 32, .int 32]
  (.struct false [.int 32, .int 1]) == "llvm.sadd.with.overflow.i32"
#guard mangled "llvm.umul.with.overflow" .umulWithOverflow [.vec 4 (.int 32), .vec 4 (.int 32)]
  (.struct false [.vec 4 (.int 32), .vec 4 (.int 1)]) == "llvm.umul.with.overflow.v4i32"
#guard mangled "llvm.expect" .expect [.int 64, .int 64] (.int 64) == "llvm.expect.i64"
#guard mangled "llvm.ctlz" .ctlz [.int 32, .int 1] (.int 32) == "llvm.ctlz.i32"
#guard mangled "llvm.abs" .abs [.vec 4 (.int 32), .int 1] (.vec 4 (.int 32)) == "llvm.abs.v4i32"
#guard mangled "llvm.fabs" .fabs [.fp .half] (.fp .half) == "llvm.fabs.f16"
#guard mangled "llvm.copysign" .copysign [.fp .bfloat, .fp .bfloat] (.fp .bfloat) ==
  "llvm.copysign.bf16"
#guard mangled "llvm.fma" .fma [.fp .float, .fp .float, .fp .float] (.fp .float) == "llvm.fma.f32"
#guard mangled "llvm.fmuladd" .fmuladd [.fp .double, .fp .double, .fp .double] (.fp .double) ==
  "llvm.fmuladd.f64"
#guard mangled "llvm.sqrt" .sqrt [.fp .x86_fp80] (.fp .x86_fp80) == "llvm.sqrt.f80"
#guard mangled "llvm.rint" (.fround .roundeven) [.fp .fp128] (.fp .fp128) == "llvm.rint.f128"
#guard mangled "llvm.nearbyint" (.fround .roundeven) [.vec 2 (.fp .double)] (.vec 2 (.fp .double))
  == "llvm.nearbyint.v2f64"
#guard mangled "llvm.minnum" (.fminmax .minnum) [.fp .float, .fp .float] (.fp .float) ==
  "llvm.minnum.f32"
#guard mangled "llvm.maximumnum" (.fminmax .maximumnum) [.vec 4 (.fp .double), .vec 4 (.fp .double)]
  (.vec 4 (.fp .double)) == "llvm.maximumnum.v4f64"
#guard mangled "llvm.eh.typeid.for" .ehTypeidFor [.ptr] (.int 32) == "llvm.eh.typeid.for.p0"
#guard mangled "llvm.trap" .trap [] .void == "llvm.trap"

/-! ## Names by themselves: the longest base, a suffix only on an overloaded intrinsic -/

#guard (intrinsicOf? "llvm.memcpy.inline.p0.p0.i64" |>.toOption) == some (some .memcpyInline)
-- `llvm.returnaddress` is overloaded on its result (LLVM prints `llvm.returnaddress.p0`).
#guard (intrinsicOf? "llvm.returnaddress.p0" |>.toOption) == some (some .returnAddress)
#guard (intrinsicOf? "llvm.returnaddress" |>.toOption) == some (some .returnAddress)
#guard (intrinsicOf? "llvm.memset.inline.p0.i64" |>.toOption) == some (some .memset)
#guard (intrinsicOf? "llvm.sqrt" |>.toOption) == some (some .sqrt)
-- `llvm.minimumnum.f32` does not extend the base `llvm.minimum` (no `.` after it).
#guard (intrinsicOf? "llvm.minimum.f32" |>.toOption) == some (some (.fminmax .minimum))
#guard (intrinsicOf? "llvm.minimumnum.f32" |>.toOption) == some (some (.fminmax .minimumnum))
#guard (intrinsicOf? "llvm.maxnum.f64" |>.toOption) == some (some (.fminmax .maxnum))
#guard (intrinsicOf? "llvm.trap" |>.toOption) == some (some .trap)
#guard (intrinsicOf? "llvm.trap.i32").toBool == false
#guard (intrinsicOf? "llvm.assume.i1").toBool == false
#guard (intrinsicOf? "llvm.sideeffect.i8").toBool == false

/-! ## Undeclared and declared: the call's type against the declaration's -/

/-- A function `@f(ptr %p)` running `call`, after the declarations `decls`. -/
def callIn (decls call : String) : String :=
  s!"{decls}\ndefine void @f(ptr %p) \{\n  {call}\n  ret void\n}\n"

-- Undeclared: LLVM's parser declares it at the call's type.
#guard wfOk (callIn "" "call double @llvm.sqrt.f64(double 4.0)")
#guard wfOk (callIn "" "call double @llvm.sqrt(double 4.0)")
#guard wfOk (callIn "" "call double @llvm.sqrt.f32(double 4.0)")
-- The shape of LLVM's own llubi tests (`intr_int_arith.ll`).
#guard wfOk (callIn "" "call i2 @llvm.scmp.i32(i32 10, i32 20)")
-- Declared: the call at the declaration's type, named by its mangling.
#guard wfOk (callIn "declare double @llvm.sqrt.f64(double)"
  "call double @llvm.sqrt.f64(double 4.0)")

/-- The call is rejected as invalid IR, with LLVM's message. -/
def incompatible (decl call : String) : Bool :=
  rejects (callIn decl call) "Intrinsic called with incompatible signature" &&
    ErrKind.of (errOf (callIn decl call)) == .invalid

/-- The call is rejected as `unsupported`: LLVM renames the declaration. -/
def renamed (decl call : String) : Bool :=
  rejects (callIn decl call) "LLVM renames" && ErrKind.of (errOf (callIn decl call)) == .unsupported

-- At a type other than the declaration's, whatever the name: `llvm-as` 23.1.5 rejects all three.
#guard incompatible "declare float @llvm.sqrt.f32(float)" "call double @llvm.sqrt.f32(double 4.0)"
#guard incompatible "declare double @llvm.sqrt.f32(double)" "call float @llvm.sqrt.f32(float 4.0)"
#guard incompatible "declare i64 @llvm.umax.i32(i64, i64)" "call i32 @llvm.umax.i32(i32 1, i32 2)"
-- At the type of a declaration whose name is not its mangling, which `llvm-as` 23.1.5 accepts,
-- renaming the declaration (`llvm.sqrt.f64`, `llvm.stacksave.p0`, …).
#guard renamed "declare double @llvm.sqrt.f32(double)" "call double @llvm.sqrt.f32(double 4.0)"
#guard renamed "declare double @llvm.sqrt(double)" "call double @llvm.sqrt(double 4.0)"
-- The names of older Clang, from before these intrinsics were overloaded on the pointer.
#guard renamed "declare ptr @llvm.stacksave()" "%s = call ptr @llvm.stacksave()"
#guard renamed "declare void @llvm.stackrestore(ptr)" "call void @llvm.stackrestore(ptr %p)"
#guard renamed "declare i32 @llvm.eh.typeid.for(ptr)" "%t = call i32 @llvm.eh.typeid.for(ptr %p)"

/-! ## A suffix on an intrinsic that is not overloaded

Undeclared, LLVM 23.1.6 rejects the name ("unknown intrinsic"), in unreachable code too: invalid
IR. Declared, it reads an unknown `llvm.*` function: `unsupported`. -/

/-- `call` in an unreachable block of a definition, after `decls`. -/
def deadCallIn (decls call : String) : String :=
  s!"{decls}\ndefine void @f(ptr %p) \{\n  ret void\ndead:\n  {call}\n  ret void\n}\n"

#guard rejects (callIn "" "call void @llvm.trap.i32()") "LLVM: unknown intrinsic 'llvm.trap.i32'"
#guard ErrKind.of (errOf (callIn "" "call void @llvm.trap.i32()")) == .invalid
#guard ErrKind.of (errOf (deadCallIn "" "call void @llvm.trap.i32()")) == .invalid
#guard rejects (callIn "" "call void @llvm.assume.i1(i1 true)") "unknown intrinsic 'llvm.assume.i1'"
#guard rejects (callIn "declare void @llvm.trap.i32()" "call void @llvm.trap.i32()")
  "is not overloaded"
#guard ErrKind.of (errOf (callIn "declare void @llvm.trap.i32()" "call void @llvm.trap.i32()")) ==
  .unsupported
#guard wfOk (deadCallIn "declare void @llvm.trap.i32()" "call void @llvm.trap.i32()")
#guard wfOk (callIn "" "call void @llvm.trap()")

/-! ## An undeclared name the front end does not know

`llvm-as` 23.1.6 rejects `@llvm.nosuchintrinsic` undeclared ("unknown intrinsic") and accepts
`@llvm.sin.f64`: the front end cannot tell them apart. In reachable code both are `unsupported`
calls, as before; in unreachable code the module is `unsupported`. A known intrinsic on a pointer
of another address space is in LLVM's table: skipped in unreachable code, as before. -/

#guard ErrKind.of (errOf (callIn "" "call void @llvm.nosuchintrinsic()")) == .unsupported
#guard rejects (deadCallIn "" "call void @llvm.nosuchintrinsic()")
  "unsupported undeclared intrinsic @llvm.nosuchintrinsic"
#guard rejects (deadCallIn "" "%y = call double @llvm.sin.f64(double 1.0)")
  "unsupported undeclared intrinsic @llvm.sin.f64"
#guard wfOk (deadCallIn "declare double @llvm.sin.f64(double)"
  "%y = call double @llvm.sin.f64(double 1.0)")
#guard wfOk (deadCallIn "" "call void @llvm.memset.p1.i64(ptr addrspace(1) null, i8 0, i64 0, i1 false)")
#guard wfOk (deadCallIn "" "call void @llvm.donothing()")

/-! ## The address of an `llvm.*` function

Invalid IR, declared or not, known or not, in unreachable code too (`llvm-as` 23.1.6: "Invalid
user of intrinsic instruction!", "intrinsic can only be used as callee"). -/

/-- A store of `@name`'s address, reachable (`dead = false`) or not. -/
def addrOf (decls name : String) (dead : Bool) : String :=
  s!"{decls}\ndefine void @f(ptr %p) \{\n{if dead then "  ret void\ndead:\n" else ""}  \
  store ptr @{name}, ptr %p\n  ret void\n}\n"

#guard [("declare void @llvm.trap()", "llvm.trap"), ("", "llvm.trap"),
    ("declare double @llvm.sin.f64(double)", "llvm.sin.f64"), ("", "llvm.sin.f64"),
    ("declare void @llvm.trap.i32()", "llvm.trap.i32"), ("", "llvm.nosuchintrinsic")].all
  fun (d, n) => [false, true].all fun dead =>
    rejects (addrOf d n dead) "cannot be taken (LLVM: Invalid user of intrinsic instruction!)" &&
      ErrKind.of (errOf (addrOf d n dead)) == .invalid
-- A global variable named `llvm.*` is not a function: its address is a global's.
#guard wfOk ("@llvm.my.table = global i32 0\n" ++ addrOf "" "llvm.my.table" false)

/-! ## Debug records with calls of the old debug intrinsics

`llvm-as` 23.1.6 rejects both orders, across functions and in unreachable code; `llvm.dbg.label` is
not an old-format intrinsic there. -/

/-- A definition with a debug record or a call of `llvm.dbg.value` (or `llvm.dbg.label`), and the
metadata both need. -/
def dbgMod (body : String) : String := s!"define void @f(i32 %x) !dbg !4 \{\n{body}  ret void\n}
declare void @llvm.dbg.value(metadata, metadata, metadata)\ndeclare void @llvm.dbg.label(metadata)
!llvm.dbg.cu = !\{!0}\n!llvm.module.flags = !\{!3}
!0 = distinct !DICompileUnit(language: DW_LANG_C99, file: !1, emissionKind: FullDebug)
!1 = !DIFile(filename: \"a.c\", directory: \"/\")\n!3 = !\{i32 2, !\"Debug Info Version\", i32 3}
!4 = distinct !DISubprogram(name: \"f\", scope: !1, file: !1, line: 1, type: !5, unit: !0, \
spFlags: DISPFlagDefinition)\n!5 = !DISubroutineType(types: !6)\n!6 = !\{null}
!7 = !DILocalVariable(name: \"x\", scope: !4, file: !1, line: 1, type: !9)
!8 = !DILocation(line: 1, scope: !4)\n!9 = !DIBasicType(name: \"int\", size: 32, encoding: DW_ATE_signed)
!10 = !DILabel(scope: !4, name: \"l\", file: !1, line: 1)\n"

def dbgCall : String :=
  "  call void @llvm.dbg.value(metadata i32 %x, metadata !7, metadata !DIExpression()), !dbg !8\n"
def dbgRecord : String := "    #dbg_value(i32 %x, !7, !DIExpression(), !8)\n"

#guard wfOk (dbgMod dbgCall) && wfOk (dbgMod dbgRecord)
#guard rejects (dbgMod (dbgCall ++ dbgRecord)) "debug record should not appear in a module"
#guard rejects (dbgMod (dbgRecord ++ dbgCall)) "debug record should not appear in a module"
#guard rejects (dbgMod (dbgRecord ++ "  br label %e\ndead:\n" ++ dbgCall ++ "  br label %e\ne:\n"))
  "debug record should not appear in a module"
#guard wfOk (dbgMod (dbgRecord ++ "  call void @llvm.dbg.label(metadata !10), !dbg !8\n"))

/-! ## One family per overload shape: declared, called at its type, then at another -/

/-- Declaration, a call at its type, a call at another type under the same name. -/
def families : List (String × String × String) :=
  [("declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)",
    "call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr %p, i64 0, i1 false)",
    "call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr %p, i32 0, i1 false)"),
   ("declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)",
    "call void @llvm.memset.p0.i64(ptr %p, i8 0, i64 0, i1 false)",
    "call void @llvm.memset.p0.i64(ptr %p, i8 0, i32 0, i1 false)"),
   ("declare i64 @llvm.objectsize.i64.p0(ptr, i1, i1, i1)",
    "call i64 @llvm.objectsize.i64.p0(ptr %p, i1 false, i1 false, i1 false)",
    "call i32 @llvm.objectsize.i64.p0(ptr %p, i1 false, i1 false, i1 false)"),
   ("declare i64 @llvm.expect.i64(i64, i64)",
    "call i64 @llvm.expect.i64(i64 1, i64 1)",
    "call i32 @llvm.expect.i64(i32 1, i32 1)"),
   ("declare i32 @llvm.umax.i32(i32, i32)",
    "call i32 @llvm.umax.i32(i32 1, i32 2)",
    "call i64 @llvm.umax.i32(i64 1, i64 2)"),
   ("declare i32 @llvm.ctlz.i32(i32, i1)",
    "call i32 @llvm.ctlz.i32(i32 1, i1 false)",
    "call i16 @llvm.ctlz.i32(i16 1, i1 false)"),
   ("declare i32 @llvm.ctpop.i32(i32)",
    "call i32 @llvm.ctpop.i32(i32 1)",
    "call i8 @llvm.ctpop.i32(i8 1)"),
   ("declare i32 @llvm.fshl.i32(i32, i32, i32)",
    "call i32 @llvm.fshl.i32(i32 1, i32 2, i32 3)",
    "call i64 @llvm.fshl.i32(i64 1, i64 2, i64 3)"),
   ("declare { i32, i1 } @llvm.sadd.with.overflow.i32(i32, i32)",
    "call { i32, i1 } @llvm.sadd.with.overflow.i32(i32 1, i32 2)",
    "call { i64, i1 } @llvm.sadd.with.overflow.i32(i64 1, i64 2)"),
   ("declare i8 @llvm.uadd.sat.i8(i8, i8)",
    "call i8 @llvm.uadd.sat.i8(i8 1, i8 2)",
    "call i16 @llvm.uadd.sat.i8(i16 1, i16 2)"),
   ("declare <4 x i32> @llvm.smax.v4i32(<4 x i32>, <4 x i32>)",
    "call <4 x i32> @llvm.smax.v4i32(<4 x i32> zeroinitializer, <4 x i32> zeroinitializer)",
    "call <2 x i32> @llvm.smax.v4i32(<2 x i32> zeroinitializer, <2 x i32> zeroinitializer)"),
   ("declare double @llvm.fabs.f64(double)",
    "call double @llvm.fabs.f64(double 1.0)",
    "call float @llvm.fabs.f64(float 1.0)"),
   ("declare float @llvm.floor.f32(float)",
    "call float @llvm.floor.f32(float 1.0)",
    "call double @llvm.floor.f32(double 1.0)"),
   ("declare double @llvm.copysign.f64(double, double)",
    "call double @llvm.copysign.f64(double 1.0, double 1.0)",
    "call float @llvm.copysign.f64(float 1.0, float 1.0)"),
   ("declare double @llvm.fma.f64(double, double, double)",
    "call double @llvm.fma.f64(double 1.0, double 1.0, double 1.0)",
    "call float @llvm.fma.f64(float 1.0, float 1.0, float 1.0)"),
   ("declare i8 @llvm.ucmp.i8.i32(i32, i32)",
    "call i8 @llvm.ucmp.i8.i32(i32 1, i32 2)",
    "call i2 @llvm.ucmp.i8.i32(i32 1, i32 2)"),
   ("declare ptr @llvm.stacksave.p0()",
    "call ptr @llvm.stacksave.p0()",
    "call ptr @llvm.stacksave.p0(i32 0)")]

#guard families.all fun (d, good, _) => wfOk (callIn d good)
-- The last family's other call has a type `stacksave` does not take: rejected all the same.
#guard families.all fun (d, _, bad) => incompatible d bad

end LLVM2Lean.Tests.Frontend.Elab.Intrinsics
