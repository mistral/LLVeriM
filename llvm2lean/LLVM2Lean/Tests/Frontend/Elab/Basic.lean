import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Syntax.Loop

/-!
# Tests of the elaborator (`LLVM2Lean.Frontend.Elab`)

Small `.ll` modules, elaborated and inspected: the block numbering (reverse post-order), the
dominator certificate (`idom`, `inherit`), levels of operands, phis as parameters and jump
arguments, `invoke` and landing pads, attributes and value metadata, and the rejections. Every
module that elaborates is also checked by `IR.Module.wf`, the trusted gate after the elaborator.
-/

namespace LLVM2Lean.Tests.Frontend.Elab

open LLVM2Lean FVM LLVM2Lean.Frontend LLVM2Lean.IR

/-- The elaborated module, or the empty module on error. -/
def elab! (s : String) : IR.Module := (elaborateText s).toOption.getD {}

/-- The elaboration error, or `""`. -/
def errOf (s : String) : String :=
  match elaborateText s with
  | .ok _ => ""
  | .error e => e

/-- Elaboration succeeds and the checker accepts the result. -/
def wfOk (s : String) : Bool :=
  match elaborateText s with
  | .ok m => m.check
  | .error _ => false

/-- The error mentions `frag`. -/
def rejects (s frag : String) : Bool := ((errOf s).splitOn frag).length > 1

def Opd.lvl? : Opd → Option Nat
  | .loc l => some l
  | .const _ => none

/-- The edges of a terminator: target and argument levels (`none` for a constant). -/
def termSig : Term → List (Nat × List (Option Nat))
  | .br j => [(j.target, j.args.map Opd.lvl?)]
  | .condBr _ t f => [(t.target, t.args.map Opd.lvl?), (f.target, f.args.map Opd.lvl?)]
  | .switch _ _ d cs => (d.target, d.args.map Opd.lvl?) :: cs.map fun c =>
      (c.2.target, c.2.args.map Opd.lvl?)
  | .invoke _ n u => [(n.target, n.args.map Opd.lvl?), (u.target, u.args.map Opd.lvl?)]
  | .indirectbr _ ts => ts.map fun j => (j.target, j.args.map Opd.lvl?)
  | .ret _ | .resume _ | .unreachable => []

/-- The certificate and parameters of every block of the first function. -/
def shape (m : IR.Module) : List (Option Label × Nat × List Ty) :=
  ((m.funcs[0]?.map (·.blocks.toList)).getD []).map fun b => (b.idom, b.inherit, b.params)

def block (m : IR.Module) (f l : Nat) : Block :=
  ((m.funcs[f]?.bind (·.blocks[l]?))).getD default

/-! ## A loop: phis become parameters, the bound stays in the inherited prefix -/

def loopSrc := "
define i32 @sum(i32 %n) {
entry:
  br label %loop
loop:
  %i = phi i32 [0, %entry], [%i1, %body]
  %acc = phi i32 [0, %entry], [%acc1, %body]
  %c = icmp slt i32 %i, %n
  br i1 %c, label %body, label %exit
body:
  %acc1 = add i32 %acc, %i
  %i1 = add nsw i32 %i, 1
  br label %loop
exit:
  ret i32 %acc
}"

#guard wfOk loopSrc
-- Reverse post-order: entry, loop, exit, body; `idom l < l`.
#guard shape (elab! loopSrc) ==
  [(none, 0, [.int 32]), (some 0, 1, [.int 32, .int 32]), (some 1, 4, []), (some 1, 4, [])]
-- The entry jumps with two constants; the back edge passes `%i1` (level 5) and `%acc1` (4).
#guard termSig (block (elab! loopSrc) 0 0).term == [(1, [none, none])]
#guard termSig (block (elab! loopSrc) 0 1).term == [(3, []), (2, [])]
#guard termSig (block (elab! loopSrc) 0 3).term == [(1, [some 5, some 4])]
-- `%n` is read at level 0 in the loop header: never loop-carried.
#guard match (block (elab! loopSrc) 0 1).insts with
  | [.icmp .slt false (.int 32) (.loc 1) (.loc 0)] => true
  | _ => false
#guard match (block (elab! loopSrc) 0 2).term with
  | .ret (some (.loc 2)) => true
  | _ => false

/-! ## A diamond: the join's parameter, the arms' jump arguments -/

def diamondSrc := "
define i32 @max(i32 %a, i32 %b) {
  %c = icmp sgt i32 %a, %b
  br i1 %c, label %t, label %f
t:
  br label %j
f:
  br label %j
j:
  %r = phi i32 [%a, %t], [%b, %f]
  ret i32 %r
}"

#guard wfOk diamondSrc
-- RPO from the entry visiting `%t` first: entry, f, t, j. The join's idom is the entry.
#guard shape (elab! diamondSrc) ==
  [(none, 0, [.int 32, .int 32]), (some 0, 3, []), (some 0, 3, []), (some 0, 3, [.int 32])]
#guard termSig (block (elab! diamondSrc) 0 1).term == [(3, [some 1])]
#guard termSig (block (elab! diamondSrc) 0 2).term == [(3, [some 0])]
#guard match (block (elab! diamondSrc) 0 3).term with
  | .ret (some (.loc 3)) => true
  | _ => false

/-! ## `invoke` and a landing pad -/

def invokeSrc := "
declare i32 @mayThrow(i32)
declare i32 @__gxx_personality_v0(...)
define i32 @g(i32 %x) personality ptr @__gxx_personality_v0 {
entry:
  %r = invoke i32 @mayThrow(i32 %x) to label %ok unwind label %lp
ok:
  %s = add i32 %r, 1
  ret i32 %s
lp:
  %e = landingpad { ptr, i32 } cleanup catch ptr null
  resume { ptr, i32 } %e
}"

#guard wfOk invokeSrc
-- Order entry, lp, ok. `%ok` is entered only by the normal edge, so it receives the call result
-- as a parameter; the edge passes it at level 1 (the source scope length).
#guard shape (elab! invokeSrc) ==
  [(none, 0, [.int 32]), (some 0, 1, [Ty.lpad]), (some 0, 1, [.int 32])]
#guard termSig (block (elab! invokeSrc) 0 0).term == [(2, [some 1]), (1, [])]
#guard (block (elab! invokeSrc) 0 1).landing == some { cleanup := true, catches := [.all] }
#guard match (block (elab! invokeSrc) 0 1).term with
  | .resume (.loc 1) => true
  | _ => false
#guard match (block (elab! invokeSrc) 0 0).term with
  | .invoke { callee := .external 0, args := [⟨.int 32, .loc 0, _⟩], .. } _ _ => true
  | _ => false
#guard match (elab! invokeSrc).funcs[0]?.bind (·.personality) with
  | some (IR.Const.extern 1) => true
  | _ => false

/-- An invoke whose normal destination is a loop header: the result reaches the loop through an
extra parameter, which the back edge passes on. -/
def invokeLoopSrc := "
declare i32 @mayThrow(i32)
declare i32 @__gxx_personality_v0(...)
define void @k() personality ptr @__gxx_personality_v0 {
entry:
  %r = invoke i32 @mayThrow(i32 0) to label %loop unwind label %lp
loop:
  %i = phi i32 [0, %entry], [%i1, %loop]
  %i1 = add i32 %i, %r
  %c = icmp slt i32 %i1, 10
  br i1 %c, label %loop, label %done
done:
  ret void
lp:
  %e = landingpad { ptr, i32 } cleanup
  resume { ptr, i32 } %e
}"

#guard wfOk invokeLoopSrc
#guard (block (elab! invokeLoopSrc) 0 2).params == [.int 32, .int 32]
#guard termSig (block (elab! invokeLoopSrc) 0 0).term == [(2, [none, some 0]), (1, [])]
#guard termSig (block (elab! invokeLoopSrc) 0 2).term == [(2, [some 2, some 1]), (3, [])]

/-- The result of an invoke used in a block the normal edge does not dominate. -/
def invokeEscapeSrc := "
declare i32 @mayThrow(i32)
declare i32 @__gxx_personality_v0(...)
define i32 @k(i1 %b) personality ptr @__gxx_personality_v0 {
entry:
  br i1 %b, label %a, label %j
a:
  %r = invoke i32 @mayThrow(i32 0) to label %j unwind label %lp
j:
  %x = phi i32 [0, %entry], [1, %a]
  ret i32 %r
lp:
  %e = landingpad { ptr, i32 } cleanup
  resume { ptr, i32 } %e
}"

#guard rejects invokeEscapeSrc "normal edge does not dominate"

/-! ## No-op lowering must not erase call-site noreturn -/

/-- Both assembly shortcuts and a no-op intrinsic return normally. -/
def noopCallSrc (call attrs : String) : String :=
  "declare void @llvm.donothing()\ndefine i32 @main() {\n  call void " ++ call ++ " " ++ attrs ++
    "\n  ret i32 7\n}"

#guard (["@llvm.donothing()", "asm sideeffect \"\", \"~{memory}\"()",
    "asm \"\", \"~{memory}\"()"].all fun call =>
  rejects (noopCallSrc call "noreturn") "unsupported noreturn" &&
  rejects (noopCallSrc call "convergent") "unsupported attribute convergent" &&
  wfOk (noopCallSrc call "") && wfOk (noopCallSrc call "nounwind willreturn"))

-- Attribute groups are expanded before the same validation.
#guard rejects (noopCallSrc "@llvm.donothing()" "#0" ++
  "\nattributes #0 = { noreturn }") "unsupported noreturn"

/-! ## No-op lowering must not drop operand bundles -/

/-- A no-op intrinsic's call with operand bundles `call`. -/
def noopBundleSrc (call : String) : String :=
  "declare void @llvm.donothing()\ndeclare void @llvm.prefetch.p0(ptr, i32, i32, i32)\n" ++
    "define i32 @main(ptr %p) {\n  call void " ++ call ++ "\n  ret i32 7\n}"

-- A bundle gives the call effects of its own, so dropping it changes the program: refused.
#guard (["@llvm.donothing() [ \"align\"(ptr %p, i64 16) ]",
    "@llvm.donothing() [ \"deopt\"() ]",
    "@llvm.prefetch.p0(ptr %p, i32 0, i32 3, i32 1) [ \"foo\"(ptr %p) ]"].all fun call =>
  rejects (noopBundleSrc call) "unsupported operand bundle")
#guard wfOk (noopBundleSrc "@llvm.donothing()")
#guard wfOk (noopBundleSrc "@llvm.prefetch.p0(ptr %p, i32 0, i32 3, i32 1)")

/-! ## Calls, attributes and value metadata -/

def callSrc := "
declare noundef i32 @ext(ptr noundef nonnull align 4 dereferenceable(8) captures(none), i32 range(i32 0, 10)) memory(argmem: read) nounwind willreturn
define i32 @h(ptr %p) {
  %v = call noundef i32 @ext(ptr nonnull %p, i32 3) #0, !range !0
  %w = load i32, ptr %p, align 4, !noundef !1
  %m = call i32 @llvm.umax.i32(i32 %v, i32 %w)
  call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr %p, i64 0, i1 false)
  ret i32 %m
}
declare i32 @llvm.umax.i32(i32, i32)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
attributes #0 = { nounwind }
!0 = !{i32 0, i32 5}
!1 = !{}"

#guard wfOk callSrc
#guard (elab! callSrc).decls.size == 1
#guard (elab! callSrc).decls[0]!.paramAttrs ==
  [{ noundef := true, nonnull := true, align := some 4, deref := 8, captures := .none },
   { range := some (0, 10) }]
#guard (elab! callSrc).decls[0]!.retAttrs == { noundef := true }
#guard (elab! callSrc).decls[0]!.attrs ==
  { mem := { argmem := .read, inaccessiblemem := .none, errnomem := .none, other := .none },
    nounwind := true, willreturn := true }
#guard match (block (elab! callSrc) 0 0).insts with
  | [.call c, .load (.int 32) (.loc 0) 4 false md, .call u, .call mc] =>
    (c.callee matches .external 0) && c.attrs == { nounwind := true } &&
    c.retAttrs == { noundef := true } && c.md == { range := some [(0, 5)] } &&
    c.args.map (·.attrs) == [{ nonnull := true }, {}] &&
    md == { noundef := true } && (u.callee matches .intrinsic .umax) &&
    (mc.callee matches .intrinsic .memcpy) && mc.fty.ret == .void
  | _ => false

/-- The legacy spellings: `readonly` on a function is `memory(read)`, `nocapture` is
`captures(none)`. -/
def legacySrc := "
declare i32 @f(ptr nocapture) readonly
define i32 @g(ptr %p) {
  %r = call i32 @f(ptr %p)
  ret i32 %r
}"

#guard wfOk legacySrc
#guard (elab! legacySrc).decls[0]!.attrs.mem == Elab.MemEffects.all .read
#guard (elab! legacySrc).decls[0]!.paramAttrs == [{ captures := .none }]

/-- A component never implicitly grants permissions in the other capture dimension. -/
def captureSrc := "
declare void @capture(ptr captures(address_is_null), ptr captures(address),
  ptr captures(read_provenance), ptr captures(provenance),
  ptr captures(address_is_null, read_provenance), ptr captures(address, provenance))"

#guard wfOk captureSrc
#guard ((elab! captureSrc).decls[0]!.paramAttrs.map (·.captures)) ==
  [⟨.isNull, .none⟩, ⟨.all, .none⟩, ⟨.none, .read⟩, ⟨.none, .all⟩,
   ⟨.isNull, .read⟩, .all]
#guard Elab.captureJoin [.read_provenance, .address] ==
  Elab.captureJoin [.address, .read_provenance]
-- A checked site does not merge unequal provenance permissions: the join would lose the other
-- channel's restriction (less UB). An environment site joins them (exact for a built-in, whose
-- behaviour is judged against the declaration; for the other externals, docs: pointers, "Capture
-- through the return channel").
#guard (Elab.elabCaptures .env [.address] (some [.provenance])).toOption == some .all
#guard (Elab.elabCaptures .env [] (some [.address, .provenance])).toOption == some .all
#guard ([Elab.AttrSite.checked, .checkedPending].all fun site =>
  (Elab.elabCaptures site [.provenance] (some [.address]) matches .error _) &&
  (Elab.elabCaptures site [.address] (some [.provenance]) matches .error _) &&
  (Elab.elabCaptures site [] (some [.address, .provenance]) matches .error _) &&
  (Elab.elabCaptures site [.read_provenance] (some [.address]) matches .error _) &&
  (Elab.elabCaptures site [.address, .provenance] (some [.address_is_null]) matches .error _))
-- A read of the address while the call runs is refused, never UB: a checked site keeps the lower permission
-- (a check that cannot tell the channels apart refuses what either forbids), an environment site
-- the join.
#guard ([Elab.AttrSite.checked, .checkedPending].all fun site =>
  (Elab.elabCaptures site [.address_is_null] (some [.address])).toOption ==
    some ⟨.isNull, .none⟩ &&
  (Elab.elabCaptures site [.address] (some [.address_is_null])).toOption ==
    some ⟨.isNull, .none⟩ &&
  (Elab.elabCaptures site [.address, .read_provenance] (some [.read_provenance])).toOption ==
    some ⟨.none, .read⟩)
#guard (Elab.elabCaptures .env [.address_is_null] (some [.address])).toOption ==
  some ⟨.all, .none⟩
#guard (Elab.elabCaptures .env [.address, .read_provenance] (some [.read_provenance])).toOption ==
  some ⟨.all, .read⟩

/-- A returned argument tests the capture clause at the definition and at a call to it. -/
def captureRetSrc (definition site : String) : String :=
  "define ptr @f(ptr captures(" ++ definition ++ ") %p) {\n  ret ptr %p\n}\n" ++
  "define ptr @g(ptr %p) {\n  %q = call ptr @f(ptr " ++ site ++ " %p)\n  ret ptr %q\n}"

#guard (["address, provenance, ret: address_is_null", "address, provenance, ret: address",
    "address, ret: address, provenance", "read_provenance, ret: address"].all fun clause =>
  rejects (captureRetSrc clause "") "return provenance differs from the other" &&
  rejects (captureRetSrc "address, provenance" ("captures(" ++ clause ++ ")"))
    "return provenance differs from the other")
#guard wfOk (captureRetSrc "address_is_null, ret: address" "")
#guard (elab! (captureRetSrc "address_is_null, ret: address" "")).funcs[0]!.paramAttrs ==
  [{ captures := ⟨.isNull, .none⟩, capturesRetAddr := some .all }]
#guard wfOk (captureRetSrc "address, provenance" "captures(address_is_null, ret: address)")
-- On a declaration the two channels are joined, and the declaration lists the parameters whose
-- return provenance differs (`IR.FnAttrs.capturesRetJoined`, `capturesRetJoined`): the environment
-- frame's return is then `unsupported` with a pointer argument (`IR.capturesRetRefused?`).
#guard (elab! "declare ptr @h(i32, ptr captures(ret: address, provenance), ptr captures(none))"
  ).decls[0]!.attrs.capturesRetJoined == [1]
#guard (elab! "declare ptr @h(ptr captures(address, ret: address, provenance))"
  ).decls[0]!.attrs.capturesRetJoined == [0]
#guard (elab! "declare ptr @h(ptr captures(provenance, ret: address, provenance))"
  ).decls[0]!.attrs.capturesRetJoined == []

/-- The ABI attributes of structs passed and returned by value. `dead_on_return` without a byte
count is `deadOnReturn` alone (the whole block, on return and on unwind); with one, the count is
kept in `deadOnReturnBytes` (`IR.ParamAttrs.deadExtent`): `deadOnUnwind` is the attribute
`dead_on_unwind` only. -/
def abiSrc := "
%struct.S = type { i64, i64 }
declare void @f(ptr dead_on_unwind noalias writable sret(%struct.S) align 8, ptr byval(%struct.S) align 8, ptr dead_on_return, ptr dead_on_return(16))"

#guard wfOk abiSrc
#guard (elab! abiSrc).decls[0]!.paramAttrs ==
  [{ deadOnUnwind := true, noalias := true, writable := true,
     sret := some (.struct false [.int 64, .int 64]), align := some 8,
     abi := { typeId := some "%struct.S" } },
   { byval := some (.struct false [.int 64, .int 64]), align := some 8,
     abi := { typeId := some "%struct.S" } },
   { deadOnReturn := true },
   { deadOnReturn := true, deadOnReturnBytes := some 16 }]
-- The identity of a `byval`/`sret` type (`abiTypeId`): a named structure by name, a named type that
-- is not a structure by its definition (`aliasFreeTy`); `noext`, the default, is dropped.
#guard (elab! "%A = type [4 x i8]
declare void @k(ptr byval(%A) align 1, ptr byval([4 x i8]) align 1, i8 noext)").decls[0]!.paramAttrs ==
  [{ byval := some (.arr 4 (.int 8)), align := some 1, abi := { typeId := some "[4 x i8]" } },
   { byval := some (.arr 4 (.int 8)), align := some 1, abi := { typeId := some "[4 x i8]" } }, {}]
-- `dead_on_unwind dead_on_return(4)` keeps both, and the count (`dor_both.ll`).
#guard (elab! "declare void @g(ptr dead_on_unwind dead_on_return(4))").decls[0]!.paramAttrs ==
  [{ deadOnUnwind := true, deadOnReturn := true, deadOnReturnBytes := some 4 }]

/-! ## Constants, globals, types -/

def constSrc := "
%S = type { i32, ptr }
@s = global %S { i32 300, ptr @s }
@str = private constant [3 x i8] c\"hi\\00\"
@d = global double 2.5
@f = global float 0x3FB99999A0000000
@g = global ptr getelementptr inbounds (i8, ptr @str, i64 1)
@b = global i1 true
@v = global <2 x i8> splat (i8 -1)
define void @main() {
  ret void
}"

#guard wfOk constSrc
#guard (elab! constSrc).globals.map (·.ty) ==
  #[.struct false [.int 32, .ptr], .arr 3 (.int 8), .fp .double, .fp .float, .ptr, .int 1,
    .vec 2 (.int 8)]
#guard match (elab! constSrc).globals[0]!.init with
  | some (.struct false [.int 32 k, .global 0]) => k == 300
  | _ => false
#guard match (elab! constSrc).globals[2]!.init with
  | some (.cast .bitcast _ (.int 64) (.fp .double) (.int 64 k)) => k == 0x4004000000000000
  | _ => false
#guard match (elab! constSrc).globals[3]!.init with
  | some (.cast .bitcast _ (.int 32) (.fp .float) (.int 32 k)) => k == 0x3DCCCCCD
  | _ => false
#guard match (elab! constSrc).globals[4]!.init with
  | some (.gep { inbounds := true, .. } (.int 8) (.global 1) [.int 64 1]) => true
  | _ => false

-- Integer literals are truncated to their width, as `LLParser` does (`i8 300` is `44`).
#guard match (elab! "define i8 @f() {\n  ret i8 300\n}").funcs[0]!.blocks[0]!.term with
  | .ret (some (.const (.int 8 k))) => k == 44
  | _ => false

-- FP literal bits.
#guard (Elab.FpLit.bits .double "2.500000e+00").toOption == some 0x4004000000000000
#guard (Elab.FpLit.bits .double "0.1").toOption == some 0x3FB999999999999A
#guard (Elab.FpLit.bits .float "1.500000e+00").toOption == some 0x3FC00000
#guard (Elab.FpLit.bits .double "-0.0").toOption == some 0x8000000000000000
#guard (Elab.FpLit.bits .double "4.9406564584124654e-324").toOption == some 1
#guard (Elab.FpLit.bits .half "0xH3C00").toOption == some 0x3C00
#guard (Elab.FpLit.bits .double "0x1.8p1").toOption == some 0x4008000000000000
-- `LLParser` rejects a literal that overflows, or underflows to zero ("permit inexact literals").
#guard (Elab.FpLit.bits .double "1e309").toBool == false
#guard (Elab.FpLit.bits .double "1e-400").toBool == false
#guard (Elab.FpLit.bits .float "0x3FB999999999999A").toBool == false
-- `x86_fp80`, which LLVM 23 prints in decimal when exact: rounded in the x87 format (64-bit
-- significand with an explicit integer bit, `FpLit.x87Bits`), as `LLParser` does.
#guard (Elab.FpLit.bits .x86_fp80 "5.250000e+00").toOption == some 0x4001A800000000000000
#guard (Elab.FpLit.bits .x86_fp80 "1.0").toOption == some 0x3FFF8000000000000000
#guard (Elab.FpLit.bits .x86_fp80 "-0.0").toOption == some 0x80000000000000000000
#guard (Elab.FpLit.bits .x86_fp80 "0.1").toOption == some 0x3FFBCCCCCCCCCCCCCCCD
#guard (Elab.FpLit.bits .x86_fp80 "0x1.8p1").toOption == some 0x4000C000000000000000
#guard (Elab.FpLit.bits .x86_fp80 "inf").toOption == some 0x7FFF8000000000000000
#guard (Elab.FpLit.bits .x86_fp80 "-qnan").toOption == some 0xFFFFC000000000000000
-- The smallest denormal: exponent field 0, integer bit clear.
#guard (Elab.FpLit.bits .x86_fp80 "3.64519953188247460253e-4951").toOption == some 1
#guard (Elab.FpLit.bits .x86_fp80 "0xK4001A800000000000000").toOption == some 0x4001A800000000000000
#guard (Elab.FpLit.bits .x86_fp80 "1e5000").toBool == false
-- A `0x` double pattern is not an `x86_fp80` constant (`Checker.lean`: `ppc_fp128` is rejected).
#guard (Elab.FpLit.bits .x86_fp80 "0x3FB999999999999A").toBool == false

/-! ## Intrinsic names -/

#guard (Elab.intrinsicOf? "llvm.umax.i32" |>.toOption) == some (some .umax)
#guard (Elab.intrinsicOf? "llvm.memcpy.p0.p0.i64" |>.toOption) == some (some .memcpy)
#guard (Elab.intrinsicOf? "llvm.smax.v4i32" |>.toOption) == some (some .smax)
#guard (Elab.intrinsicOf? "llvm.sadd.with.overflow.i32" |>.toOption) == some (some .saddWithOverflow)
#guard (Elab.intrinsicOf? "llvm.lifetime.start.p0" |>.toOption) == some (some .lifetimeStart)
#guard (Elab.intrinsicOf? "llvm.trap" |>.toOption) == some (some .trap)
#guard (Elab.intrinsicOf? "printf" |>.toOption) == some none
-- `memcpy.inline` is its own name (not `memcpy` with a suffix) and its own intrinsic: `memcpy`
-- whose ranges may not be equal (`IR.checkInlineRanges`).
#guard (Elab.intrinsicOf? "llvm.memcpy.inline.p0.p0.i64" |>.toOption) == some (some .memcpyInline)
#guard (Elab.intrinsicOf? "llvm.memmove.inline.p0.p0.i64").toBool == false
#guard (Elab.intrinsicOf? "llvm.coro.begin").toBool == false

/-! ## CFG -/

-- An unreachable block is dropped; its phi entries are ignored.
def unreachSrc := "
define i32 @f(i32 %x) {
entry:
  br label %j
dead:
  br label %j
j:
  %r = phi i32 [%x, %entry], [7, %dead]
  ret i32 %r
}"

#guard wfOk unreachSrc
#guard (elab! unreachSrc).funcs[0]!.blocks.size == 2
#guard termSig (block (elab! unreachSrc) 0 0).term == [(1, [some 0])]

-- A use that its definition does not dominate.
#guard rejects "
define i32 @f(i1 %c) {
entry:
  br i1 %c, label %a, label %j
a:
  %x = add i32 1, 2
  br label %j
j:
  ret i32 %x
}" "does not dominate"

-- `switch` and `indirectbr` with `blockaddress`.
def switchSrc := "
@tbl = global [2 x ptr] [ptr blockaddress(@f, %a), ptr blockaddress(@f, %b)]
define i32 @f(i32 %x, ptr %t) {
entry:
  switch i32 %x, label %b [ i32 0, label %a
                            i32 -1, label %b ]
a:
  indirectbr ptr %t, [label %a, label %b]
b:
  %r = phi i32 [1, %entry], [1, %entry], [2, %a]
  ret i32 %r
}"

#guard wfOk switchSrc
#guard match (block (elab! switchSrc) 0 0).term with
  | .switch 32 (.loc 0) _ [(k0, _), (k1, _)] => k0 == 0 && k1 == 0xFFFFFFFF
  | _ => false
#guard match (elab! switchSrc).globals[0]!.init with
  | some (.arr .ptr [.blockaddr 0 a, .blockaddr 0 b]) => a != b && a != 0 && b != 0
  | _ => false

/-! ## Rejections (rejected, never dropped; docs: reading a module, "What the front end refuses") -/

def wrap (body : String) (trailer : String := "") : String :=
  "define i32 @f(i32 %a, double %d, ptr %p) {\n" ++ body ++ "\n  ret i32 0\n}\n" ++ trailer

#guard rejects (wrap "  %x = fadd fast double %d, %d") "unsupported fast-math flag fast"
#guard rejects (wrap "  %x = fcmp reassoc olt double %d, %d") "unsupported fast-math flag reassoc"
#guard rejects (wrap "  %x = fptosi <2 x double> zeroinitializer to <2 x i32>") "vectors"
-- Atomics elaborate (`LLVM2Lean/Tests/Frontend/Elab/Atomic.lean`; docs: memory model and atomic
-- orderings, "Which atomic accesses are modelled"); vector and `elementwise` ones, target scopes
-- and the `llvm.maxnum` family of `atomicrmw` operations do not.
#guard rejects (wrap "  %x = load atomic <2 x i32>, ptr %p seq_cst, align 8") "vector atomics"
#guard rejects (wrap "  fence syncscope(\"agent\") seq_cst") "unsupported syncscope"
#guard rejects (wrap "  %x = atomicrmw fmax ptr %p, double 1.0 seq_cst") "unsupported atomicrmw fmax"
#guard rejects (wrap "  %x = load i32, ptr addrspace(1) null") "address space"
#guard rejects (wrap "  call void asm sideeffect \"nop\", \"\"()") "inline assembly"
-- Integer arithmetic on a vector carries its lane count; on a vector of pointers it is invalid.
#guard wfOk (wrap "  %x = add nsw <2 x i32> zeroinitializer, splat (i32 1)")
#guard match (block (elab! (wrap "  %x = udiv exact <4 x i8> splat (i8 4), splat (i8 2)")) 0 0).insts with
  | [.bin .udiv fl 8 _ _ (some 4)] => fl.exact
  | _ => false
#guard rejects (wrap "  %x = add <2 x ptr> zeroinitializer, zeroinitializer")
  "integer arithmetic on <2 x ptr> (LLVM: invalid operand type for instruction)"
#guard Elab.ErrKind.of (errOf (wrap "  %x = add <2 x ptr> zeroinitializer, zeroinitializer")) ==
  .invalid
#guard rejects (wrap "  call void @llvm.assume(i1 true) [ \"dereferenceable\"(ptr %p, i64 4) ]"
  "declare void @llvm.assume(i1)") "operand bundle"
#guard rejects (wrap "  call void @llvm.coro.end()" "declare void @llvm.coro.end()")
  "unsupported intrinsic"
#guard rejects (wrap "  %x = load i32, ptr %p, !range !0" "!0 = !{i32 1, i32 1}")
  "malformed !range"
#guard rejects (wrap "  %x = load i32, ptr %p, !invariant.load !0" "!0 = !{}")
  "!invariant.load"
#guard rejects "
declare i32 @mayThrow(i32)
declare i32 @p(...)
define i32 @g(i32 %x) personality ptr @p {
entry:
  %r = invoke i32 @mayThrow(i32 %x) to label %ok unwind label %lp
ok:
  ret i32 %r
lp:
  %e = landingpad { ptr, i32 } cleanup
  resume { ptr, i32 } %e
}" "personality"
#guard rejects "
declare i32 @mayThrow(i32)
declare i32 @__gxx_personality_v0(...)
define i32 @g(i32 %x) personality ptr @__gxx_personality_v0 {
entry:
  %r = invoke i32 @mayThrow(i32 %x) to label %ok unwind label %lp
ok:
  ret i32 %r
lp:
  %e = landingpad { ptr, i32 } filter [0 x ptr] zeroinitializer
  resume { ptr, i32 } %e
}" "filter"
-- A variadic definition is elaborated (docs: calls, "Variable arguments"); the `va_arg` instruction
-- is not.
#guard rejects "define void @f(i32 %n, ...) {\n  %ap = alloca ptr\n  %x = va_arg ptr %ap, i32\n  ret void\n}"
  "va_arg"
#guard rejects "@x = thread_local global i32 0" "thread_local"
#guard rejects "%T = type opaque\n@x = external global %T" "opaque"
-- An opaque type has no layout. Where LLVM accepts an unsized type (an external global's value
-- type, a function's result, `sret`) it is valid IR the semantics cannot lay out: `unsupported`.
-- Where a size or a value is needed it is invalid IR, as llvm-as says.
def withOpaque (s : String) : String := "%T = type opaque\n" ++ s
#guard Elab.ErrKind.of (errOf (withOpaque "@x = external global %T")) == .unsupported
#guard Elab.ErrKind.of (errOf (withOpaque "@x = external global { i32, [2 x %T] }")) ==
  .unsupported
#guard Elab.ErrKind.of (errOf (withOpaque "declare %T @h()")) == .unsupported
#guard Elab.ErrKind.of (errOf (withOpaque "define %T @h() {\n  unreachable\n}")) == .unsupported
#guard Elab.ErrKind.of (errOf (withOpaque "declare void @g(ptr sret(%T))")) == .unsupported
#guard Elab.ErrKind.of (errOf (withOpaque "@x = global %T zeroinitializer")) == .invalid
#guard Elab.ErrKind.of (errOf (withOpaque "@x = external global <2 x %T>")) == .invalid
#guard Elab.ErrKind.of (errOf (withOpaque "declare void @g(%T)")) == .invalid
#guard Elab.ErrKind.of (errOf (withOpaque "declare void @g(ptr byval(%T))")) == .invalid
#guard Elab.ErrKind.of (errOf (withOpaque
  "define void @f(ptr %p) {\n  %v = load %T, ptr %p\n  ret void\n}")) == .invalid
#guard Elab.ErrKind.of (errOf (withOpaque
  "define void @f() {\n  %v = alloca %T\n  ret void\n}")) == .invalid
-- Byte types are supported at whole bytes only (docs: types and values, "Byte types at whole bytes
-- only").
#guard rejects "define void @f(b12 %x) {\n  ret void\n}" "not a multiple of 8"
#guard rejects "define void @f(<2 x b8> %x) {\n  ret void\n}" "vectors of byte types"

#guard rejects (wrap "  %x = load i32, ptr %p, !tbaa !7") "undefined metadata"

/-- A K&R-style direct call through a variadic type with as many arguments as the non-variadic
callee's parameters (`FnTy.knrCompatible`, shape 1) stays direct, at the callee's type: x86-64 SysV
defines it (docs: calls, "Calls at another type"). -/
def knrSrc := "
define i32 @f(i32 %a, i32 %b) {
  %r = sub i32 %a, %b
  ret i32 %r
}
define i32 @main() {
  %r = call i32 (i32, i32, ...) @f(i32 1, i32 1)
  ret i32 %r
}"

#guard wfOk knrSrc
#guard match (block (elab! knrSrc) 1 0).insts with
  | [.call { callee := .defined 0, fty := { params := [.int 32, .int 32], varargs := false, .. },
             .. }] => true
  | _ => false

/-- Any other direct call at a type other than the callee's (here an extra argument) becomes an
indirect call through the function's address (UB on the mismatch, docs: calls, "Calls at another
type"), so that the checker accepts it. -/
def knrExtraSrc := knrSrc.replace "@f(i32 1, i32 1)" "@f(i32 1, i32 1, i32 1)"

#guard wfOk knrExtraSrc
#guard match (block (elab! knrExtraSrc) 1 0).insts with
  | [.call { callee := .indirect (.const (.func 0)), fty := { varargs := true, .. }, .. }] => true
  | _ => false

-- `volatile` is kept (the semantics reads it, `IR.volatileOk`): the elaborator does not drop the
-- flag.
#guard match (block (elab! (wrap "  %x = load volatile i32, ptr %p, align 4")) 0 0).insts with
  | [.load (.int 32) (.loc 2) 4 true _] => true
  | _ => false

-- Missing alignments: ABI for loads, preferred for allocas (structs at least 8). Without a data
-- layout the ABI alignment is LangRef's default specifications' (`i64:32:64`: 4), with x86-64's 8.
#guard match (block (elab! (wrap "  %x = load i64, ptr %p\n  %y = alloca { i8, i8 }")) 0 0).insts with
  | [.load (.int 64) _ 4 false _, .alloca _ 32 _ 8] => true
  | _ => false
#guard match (block (elab! ("target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"\n" ++
    wrap "  %x = load i64, ptr %p")) 0 0).insts with
  | [.load (.int 64) _ 8 false _] => true
  | _ => false

-- `llvm.loop.mustprogress` in a function without `mustprogress`: the latch is recorded in the
-- module's table under its new label (`IR.Module.mpLatches`), and the function is not made
-- `mustprogress`; the loop owes progress, not the function (`IR.Module.mpLoop`).
def loopMdSrc := "
define void @f(i32 %n) {
entry:
  br label %l
l:
  %i = phi i32 [0, %entry], [%j, %l]
  %j = add i32 %i, 1
  %c = icmp slt i32 %j, %n
  br i1 %c, label %l, label %e, !llvm.loop !0
e:
  ret void
}
!0 = distinct !{!0, !1}
!1 = !{!\"llvm.loop.mustprogress\"}"

#guard wfOk loopMdSrc
#guard !(elab! loopMdSrc).funcs[0]!.attrs.mustprogress
#guard (elab! loopMdSrc).mpLatches == [(0, 1)]
#guard (elab! loopMdSrc).mpLoop 0 1 == [1]

/-! ## Implicitly declared intrinsics

`LLParser` declares an undeclared `@llvm.*` at its first use; so does the elaborator. -/

def implicitIntrSrc := "
define i32 @f(i32 %a, i32 %b) {
  %m = call i32 @llvm.umax.i32(i32 %a, i32 %b)
  call void @llvm.donothing()
  ret i32 %m
}"

#guard wfOk implicitIntrSrc
#guard match (block (elab! implicitIntrSrc) 0 0).insts with
  | [.call { callee := .intrinsic .umax, .. }] => true
  | _ => false
-- An undeclared name outside `llvm.*` is still an error, and an unknown intrinsic is rejected.
#guard rejects "define void @f() {\n  call void @g()\n  ret void\n}" "undefined global @g"
#guard rejects "define void @f() {\n  call void @llvm.coro.end()\n  ret void\n}"
  "unsupported intrinsic @llvm.coro.end"
-- Its address cannot be taken.
#guard rejects "@p = global ptr @llvm.trap" "cannot be taken"

/-! ## The x86-64 data layout of LLVM < 18

Accepted, except for integer types wider than 64 bits, which it lays out differently. -/

def legacyDL (body : String) : String :=
  "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
" ++ body

#guard wfOk (legacyDL (wrap "  %x = add i64 0, 1"))
#guard rejects (legacyDL (wrap "  %x = add i128 0, 1")) "unsupported type i128 under the data layout"
#guard rejects (legacyDL (wrap "  %x = alloca { i8, [2 x i65] }")) "unsupported type i65"
#guard rejects (legacyDL "%T = type { i32, i128 }\n@g = global %T zeroinitializer") "i128"
#guard rejects (legacyDL "declare void @h(<2 x i128>)") "i128"
-- The current layout lays `i128` out as the semantics does.
#guard wfOk ("target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"\n"
  ++ wrap "  %x = add i128 0, 1")
#guard rejects "target datalayout = \"e-p:64:64:64\"" "unsupported data layout"

/-! ## The `"thread-model"` module flag (`checkThreadModel`)

Under `"single"` the module may not run a second thread: a declaration of `pthread_create` is
`unsupported`, and so is an `nvptx64` module, whose launch runs its kernel on many threads, with or
without `pthread_create`. Under `"posix"`, or in an x86-64 module without `pthread_create`, the
flag changes nothing. -/

/-- A module with `"thread-model"` set to `model`, declaring `pthread_create` when `spawn`. -/
def threadModelSrc (model : String) (spawn : Bool) : String :=
  (if spawn then "declare i32 @pthread_create(ptr, ptr, ptr, ptr)\n" else "") ++
  "define i32 @main() {\n  ret i32 0\n}\n!llvm.module.flags = !{!0}\n" ++
  s!"!0 = !\{i32 1, !\"thread-model\", !\"{model}\"}\n"

#guard rejects (threadModelSrc "single" true)
  "unsupported declaration of pthread_create under the module flag \"thread-model\""
#guard wfOk (threadModelSrc "single" false)
#guard wfOk (threadModelSrc "posix" true)

/-- A GPU module (`nvptx64`) with `"thread-model"` set to `model`: one kernel, and no thread
function, since a launch runs the kernel on many threads without `pthread_create`. -/
def threadModelGpuSrc (model : String) : String :=
  "target datalayout = \"e-p6:32:32-i64:64-i128:128-i256:256-v16:16-v32:32-n16:32:64\"\n" ++
  "target triple = \"nvptx64-nvidia-cuda\"\n" ++
  "define ptx_kernel void @k() {\n  ret void\n}\n!llvm.module.flags = !{!0}\n" ++
  s!"!0 = !\{i32 1, !\"thread-model\", !\"{model}\"}\n"

/-- The elaboration error in the GPU mode, or `""`. -/
def gpuErrOf (s : String) : String :=
  match (do elaborateWith { gpu := true } (← parseModule s) : Except String IR.Module) with
  | .ok _ => ""
  | .error e => e

/-- Elaboration in the GPU mode succeeds and the checker accepts the result. -/
def gpuWfOk (s : String) : Bool :=
  match (do elaborateWith { gpu := true } (← parseModule s) : Except String IR.Module) with
  | .ok m => m.check
  | .error _ => false

-- Under `"single"` a GPU module is refused by its target, in the GPU mode and outside it (where
-- the refusal comes before the target's); under `"posix"` it is elaborated.
#guard ((gpuErrOf (threadModelGpuSrc "single")).splitOn
  "unsupported GPU module (nvptx64) under the module flag \"thread-model\"").length > 1
#guard rejects (threadModelGpuSrc "single") "unsupported GPU module (nvptx64)"
#guard gpuWfOk (threadModelGpuSrc "posix")
#guard gpuErrOf (threadModelGpuSrc "posix") == ""

/-! ## `va_list`s in a module that may run more than one thread (`checkVaThreads`)

A module that declares `pthread_create` and calls `llvm.va_start` or `llvm.va_copy` is
`unsupported`; without `pthread_create`, or without either intrinsic, it is elaborated. -/

/-- A variadic definition calling `llvm.<va>`, in a module declaring `pthread_create` when `spawn`. -/
def vaThreadsSrc (va : String) (spawn : Bool) : String :=
  (if spawn then "declare i32 @pthread_create(ptr, ptr, ptr, ptr)\n" else "") ++
  "declare void @llvm.va_start.p0(ptr)\ndeclare void @llvm.va_end.p0(ptr)\n" ++
  "declare void @llvm.va_copy.p0(ptr, ptr)\n" ++
  "define void @f(i32 %n, ...) {\n  %ap = alloca [24 x i8], align 16\n" ++
  "  %aq = alloca [24 x i8], align 16\n  call void @llvm.va_start.p0(ptr %ap)\n" ++
  (if va == "va_copy" then "  call void @llvm.va_copy.p0(ptr %aq, ptr %ap)\n  call void @llvm.va_end.p0(ptr %aq)\n"
   else "") ++
  "  call void @llvm.va_end.p0(ptr %ap)\n  ret void\n}\n" ++
  "define i32 @main() {\n  call void (i32, ...) @f(i32 1, i32 2)\n  ret i32 0\n}\n"

#guard rejects (vaThreadsSrc "va_start" true)
  "unsupported llvm.va_start or llvm.va_copy in a module that may run more than one thread"
#guard rejects (vaThreadsSrc "va_copy" true) "may run more than one thread"
-- `va_copy` alone, in a function that is not variadic.
#guard rejects ("declare i32 @pthread_create(ptr, ptr, ptr, ptr)\n" ++
  "declare void @llvm.va_end.p0(ptr)\ndeclare void @llvm.va_copy.p0(ptr, ptr)\n" ++
  "define void @g(ptr %s) {\n  %aq = alloca [24 x i8], align 16\n" ++
  "  call void @llvm.va_copy.p0(ptr %aq, ptr %s)\n  call void @llvm.va_end.p0(ptr %aq)\n" ++
  "  ret void\n}\n") "may run more than one thread"

/-! ## The System V `va_list` only (`checkVaConv`), and the extras' registers -/

-- A variadic definition of another convention: `win64cc` (79), whose `va_list` is one pointer.
#guard rejects "define win64cc void @f(i32 %n, ...) {\n  ret void\n}" "calling convention cc 79"
-- A `va_end` in a function of another convention.
#guard rejects ("declare void @llvm.va_end.p0(ptr)\ndefine win64cc void @g(ptr %p) {\n" ++
  "  call void @llvm.va_end.p0(ptr %p)\n  ret void\n}") "calling convention cc 79"
-- `x86_64_sysvcc` (78) is the C convention's layout.
#guard wfOk "define x86_64_sysvcc void @f(i32 %n, ...) {\n  ret void\n}"
-- An extra argument passed in `R10` (`nest`): a static refusal.
#guard rejects ("declare void @f(i32, ...)\ndefine void @g() {\n" ++
  "  call void (i32, ...) @f(i32 1, ptr nest null)\n  ret void\n}")
  "unsupported nest, swiftself or swiftasync on a variable argument"
#guard wfOk (vaThreadsSrc "va_start" false)
#guard wfOk (vaThreadsSrc "va_copy" false)

/-! ## Constructs formerly behind `Elab.Options.pending`

`norecurse`, the empty `range`, `align` bundles on `llvm.assume`, `initializes` and `inrange` are
produced by default now that the semantics checks them (the last two with "based on" roots). -/

def elabP (s : String) : Except String IR.Module := do
  Elab.elabModule (← parseModule s) { pending := true }

def elabP! (s : String) : IR.Module := (elabP s).toOption.getD {}

def wfOkP (s : String) : Bool :=
  match elabP s with
  | .ok m => m.check
  | .error _ => false

def norecSrc := "
define i32 @f() norecurse {
  %x = call i32 @g()
  ret i32 %x
}
define i32 @g() norecurse {
  ret i32 0
}
declare void @h() norecurse"

-- Kept by default on definitions: the semantics checks it (`IR.enterActive`).
#guard wfOk norecSrc
#guard (elab! norecSrc).funcs.toList.all (·.attrs.norecurse)
-- On a declaration it is kept in both modes: a callback during a `norecurse` external may close a
-- cycle through it, which is not tracked, so such a callback is `unsupported`
-- (`IR.callbackRefused?`).
#guard (elab! norecSrc).decls[0]!.attrs.norecurse
#guard (elabP! norecSrc).decls[0]!.attrs.norecurse
#guard wfOk "declare void @h() norecurse"

def initSrc := "
define void @f(ptr initializes((0, 8), (16, 24)) %p) {
  store i64 0, ptr %p
  ret void
}"

-- Kept on definitions (the semantics keeps its shadow, `IR.bindRoots`).
#guard wfOk initSrc
#guard (elab! initSrc).funcs[0]!.paramAttrs == [{ initializes := [(0, 8), (16, 24)] }]
#guard wfOkP initSrc
#guard (elabP! initSrc).funcs[0]!.paramAttrs == [{ initializes := [(0, 8), (16, 24)] }]
#guard (elabP "define void @f(ptr initializes((0, 8), (8, 16)) %p) {\n  ret void\n}"
  matches .error _)
-- On a call to a definition: kept (the semantics rejects it at run time, `IR.beginCall`).
#guard wfOk "define void @g(ptr %p) {\n  ret void\n}\ndefine void @f(ptr %p) {\n  call void @g(ptr initializes((0, 4)) %p)\n  ret void\n}"
-- On a declaration: kept (the environment frame poisons the ranges, `IR.poisonInitializes`).
#guard wfOk "declare void @e(ptr initializes((0, 4)))"
#guard (elab! "declare void @e(ptr initializes((0, 4)))").decls[0]!.paramAttrs ==
  [{ initializes := [(0, 4)] }]

def inrangeSrc := "
@vt = constant [4 x ptr] zeroinitializer
@p = global ptr getelementptr inbounds inrange(-16, 16) (i8, ptr @vt, i64 16)"

#guard wfOk inrangeSrc
#guard wfOkP inrangeSrc
#guard match (elabP! inrangeSrc).globals[1]!.init with
  | some (.gep { inbounds := true, inrange := some (-16, 16), .. } (.int 8) (.global 0) _) => true
  | _ => false

def alignBundleSrc := "
define void @f(ptr %p, i32 %a) {
  call void @llvm.assume(i1 true) [ \"align\"(ptr %p, i32 16), \"align\"(ptr %p, i32 %a, i8 4) ]
  ret void
}"

-- Produced by default: the semantics checks each bundle (`IR.alignVerdict`), then, bundle by
-- bundle, the verdicts that depend on a reading (`assumeKnown`, after every bundle's decided UB).
#guard wfOk alignBundleSrc
#guard match (block (elab! alignBundleSrc) 0 0).insts with
  | [.call { callee := .intrinsic .assume, .. },
     .call { callee := .intrinsic .assumeAlign, fty := f1, args := [a1, _, o1], .. },
     .call { callee := .intrinsic .assumeAlign, fty := f2, args := [_, a2, _], .. },
     .call { callee := .intrinsic .assumeKnown, fty := f3, args := k3, .. },
     .call { callee := .intrinsic .assumeKnown, fty := f4, .. }] =>
    f1.params == [.ptr, .int 32, .int 64] && f2.params == [.ptr, .int 32, .int 8] &&
    (a1.val matches .loc 0) && (o1.val matches .const (.int 64 _)) && (a2.val matches .loc 1) &&
    f3.params == f1.params && f4.params == f2.params && k3.length == 3
  | _ => false
-- `nonnull` is checked too (`assumeNonnull`); other bundles stay rejected.
#guard match (block (elab! (wrap "  call void @llvm.assume(i1 true) [ \"nonnull\"(ptr %p) ]")) 0 0).insts with
  | [.call { callee := .intrinsic .assume, .. },
     .call { callee := .intrinsic .assumeNonnull, fty := f1, .. },
     .call { callee := .intrinsic .assumeKnown, fty := f2, .. }] =>
    f1.params == [.ptr] && f2.params == [.ptr]
  | _ => false
#guard (elabP (wrap "  call void @llvm.assume(i1 true) [ \"dereferenceable\"(ptr %p, i64 4) ]")) matches .error _

/-! ## Empty `range`, calling conventions -/

-- `range(iN 0, 0)` is the flag `rangeEmpty` (`IR.checkAttrs` poisons the value), kept by default
-- on declarations and definitions alike, as `range` is.
#guard wfOk "declare void @e(i32 range(i32 0, 0))"
#guard (elab! "declare void @e(i32 range(i32 0, 0))").decls[0]!.paramAttrs == [{ rangeEmpty := true }]
#guard (elab! "define void @f(i32 range(i32 0, 0) %x) {\n  ret void\n}").funcs[0]!.paramAttrs ==
  [{ rangeEmpty := true }]
#guard wfOk "define void @f(i32 range(i32 0, 0) %x) {\n  ret void\n}"
#guard rejects "declare void @e(i32 range(i32 5, 5))" "empty set"

def ccSrc := "
define internal fastcc i32 @k(i32 %x) {
  ret i32 %x
}
define i32 @f() {
  %r = tail call fastcc i32 @k(i32 1)
  ret i32 %r
}"

#guard wfOk ccSrc
#guard (elab! ccSrc).funcs[0]!.cc == some 8
#guard match (block (elab! ccSrc) 1 0).insts with
  | [.call { cc := some 8, .. }] => true
  | _ => false
#guard rejects "define fastcc void @k() {\n  ret void\n}\ndefine void @f() {\n  call void @k()\n  ret void\n}"
  "calling convention of the call differs"
-- A direct call at another type becomes an indirect call, whose convention the semantics does
-- not check: a non-C convention on it is rejected.
#guard rejects "define fastcc i32 @k(i32 %x) {\n  ret i32 %x\n}\ndefine i32 @f() {\n  %r = call fastcc i32 (i32, ...) @k(i32 1)\n  ret i32 %r\n}"
  "calling convention cc 8 on a call at a type"
#guard (elab! "declare cc 64 void @k()").decls[0]!.cc == some 64
#guard (elab! "declare ccc void @k()").decls[0]!.cc == none

/-! ## `llvm.memcpy.inline`, `llvm.memset.inline`: `memcpyInline` and `memset` -/

def inlineMemSrc := "
define void @f(ptr %d, ptr %s) {
  call void @llvm.memcpy.inline.p0.p0.i64(ptr %d, ptr %s, i64 8, i1 false)
  call void @llvm.memset.inline.p0.i64(ptr %d, i8 0, i64 8, i1 false)
  ret void
}"

#guard wfOk inlineMemSrc
#guard match (block (elab! inlineMemSrc) 0 0).insts with
  | [.call { callee := .intrinsic .memcpyInline, .. }, .call { callee := .intrinsic .memset, .. }] =>
    true
  | _ => false
#guard rejects (wrap "  call void @llvm.memmove.inline.p0.p0.i64(ptr %p, ptr %p, i64 8, i1 false)")
  "unsupported intrinsic"


/-! ## Empty inline-assembly barriers (`asmBarrier?`): GCC's `asm volatile ("" ::: "memory")` -/

-- With `sideeffect`: the `llvm.sideeffect` step (an event, so a loop around it is not silent).
#guard match (block (elab! (wrap
    "  call void asm sideeffect \"\", \"~{memory},~{dirflag},~{fpsr},~{flags}\"(), !srcloc !0"
    "!0 = !{i64 1}")) 0 0).insts with
  | [.call { callee := .intrinsic .sideeffect, args := [], .. }] => true
  | _ => false
#guard wfOk (wrap "  call void asm sideeffect \"\", \"~{memory}\"()")
#guard wfOk (wrap "  call void asm sideeffect \"\", \"\"()")
-- Without `sideeffect`: no step at all.
#guard (block (elab! (wrap "  call void asm \"\", \"~{memory}\"()")) 0 0).insts.isEmpty
-- Every other inline assembly is rejected: a template, an output, an input, an `invoke`.
#guard rejects (wrap "  call void asm sideeffect \"nop\", \"~{memory}\"()") "inline assembly"
#guard rejects (wrap "  %x = call i32 asm sideeffect \"\", \"=r\"()") "inline assembly"
#guard rejects (wrap "  call void asm sideeffect \"\", \"r,~{memory}\"(i32 %a)") "inline assembly"
#guard rejects "declare i32 @__gxx_personality_v0(...)
define void @f() personality ptr @__gxx_personality_v0 {
entry:
  invoke void asm sideeffect \"\", \"~{memory}\"() to label %ok unwind label %lp
ok:
  ret void
lp:
  %e = landingpad { ptr, i32 } cleanup
  resume { ptr, i32 } %e
}" "invoke of inline assembly"

/-! ## Phis: LLVM's verifier rule (`checkPhis`) -/

/-- A block `a` reached twice from `entry` (both edges of a conditional branch). -/
def twoEdges (phi : String) : String :=
  "define i32 @f(i1 %c, i32 %i, i32 %j) {\nentry:\n  br i1 %c, label %a, label %a\na:\n  %x = " ++
    phi ++ "\n  ret i32 %x\n}"

-- One entry per edge, equal values for the same block: valid.
#guard wfOk (twoEdges "phi i32 [ %i, %entry ], [ %i, %entry ]")
#guard rejects (twoEdges "phi i32 [ %i, %entry ], [ %j, %entry ]") "different values"
#guard rejects (twoEdges "phi i32 [ 1, %entry ], [ 2, %entry ]") "different values"
#guard rejects (twoEdges "phi i32 [ %i, %entry ]") "one entry per predecessor"
-- An unreachable predecessor counts; an entry for a block that is not a predecessor does not.
def unreachPred (inc : String) : String :=
  "define i32 @f() {\nentry:\n  br label %a\nb:\n  br label %a\na:\n  %x = phi i32 " ++ inc ++
    "\n  ret i32 %x\n}"
#guard wfOk (unreachPred "[ 0, %entry ], [ 1, %b ]")
#guard rejects (unreachPred "[ 0, %entry ]") "one entry per predecessor"
#guard rejects (unreachPred "[ 0, %entry ], [ 0, %entry ]") "not the predecessors"

/-! ## Definitions of intrinsics -/

#guard rejects "define void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 %n, i1 %v) {
  ret void
}" "llvm intrinsics cannot be defined"
#guard wfOk "declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)"

/-! ## Attributes on incompatible types (LLVM's `AttributeFuncs::typeIncompatible`) -/

-- Dropped by the elaborator, so checked there.
#guard rejects "declare void @e(ptr signext)" "signext applied to incompatible type"
#guard rejects "declare zeroext ptr @e()" "zeroext applied to incompatible type"
#guard rejects "declare void @e(i32 nest)" "nest applied to incompatible type"
#guard rejects "declare void @e(i32 range(i8 0, 4))" "applied to incompatible type"
#guard rejects "declare void @e(ptr range(i64 0, 4))" "applied to incompatible type"
#guard wfOk "declare signext i8 @e(i16 zeroext, ptr nest, <2 x i32> range(i32 0, 4))"
-- Kept, so checked by `Module.wf` (`ParamAttrs.typeOk`), on declarations, definitions, call sites
-- and returns.
#guard !wfOk "declare void @e(i32 nonnull)"
#guard !wfOk "declare void @e(i32 align 4)"
#guard !wfOk "declare void @e(i32 noalias)"
#guard !wfOk "declare void @e(i32 captures(none))"
#guard !wfOk "declare void @e(i32 readonly)"
#guard !wfOk "declare void @e(i32 readnone)"
#guard !wfOk "declare noundef void @e()"
#guard !wfOk "declare nonnull i32 @e()"
#guard !wfOk "define void @g(i32 align 4 %x) {\n  ret void\n}"
#guard !wfOk (wrap "  call void @e(i32 nonnull %a)" "declare void @e(i32)")
#guard !wfOk (wrap "  %x = call noalias i32 @e()" "declare i32 @e()")
-- Allowed: `align` on a vector of pointers; `writeonly` and `nofree`, which LLVM does not restrict.
#guard wfOk "declare void @e(<2 x ptr> align 8, i32 writeonly, i32 nofree)"
#guard wfOk "declare noundef nonnull align 8 ptr @e(ptr noalias captures(none) readonly)"

/-! ## `getelementptr` into a vector of non-byte-addressable elements -/

#guard !wfOk (wrap "  %g = getelementptr <2 x i1>, ptr %p, i64 0, i64 1")
#guard wfOk (wrap "  %g = getelementptr <2 x i8>, ptr %p, i64 0, i64 1")
-- The first index steps over whole vectors: no element is addressed.
#guard wfOk (wrap "  %g = getelementptr <2 x i1>, ptr %p, i64 1")

/-! ## Library calls LLVM does not recognise (`Elab.unrecognisedLibCall?`)

Not recognising a call adds no UB: the call reaches the function linked under the name, which the
semantics runs as the C library's, under a named assumption (`llvm2lean-run
--assumptions` lists these calls under `library-linked`; docs: library functions, "Functions linked
under a C library name"). The front end keeps every such call; the classifier says which calls the
assumption covers. The runs are in `LLVM2Lean/Tests/IR/Sem/Pairs/Env.lean` (`libRun`,
`libOverlap`). -/

/-- `@f` calls the built-in `memset` with the call-site attributes `site`; `decl` follows the
declaration, `caller` `@f`'s attributes. -/
def libCallSrc (decl site caller : String) : String :=
  s!"declare ptr @memset(ptr, i32, i64){decl}\n" ++
  s!"define void @f(ptr %p){caller} \{\n  %r = call ptr @memset(ptr %p, i32 0, i64 4){site}\n" ++
  "  ret void\n}\n"

/-- The shapes (declaration, call site, caller) of a call, and whether LLVM recognises it:
`nobuiltin` on the declaration or the call site unless the call site is `builtin`
(`LangRef c46feed:2188-2193, 2401-2406`); `"no-builtins"`, which a `builtin` call site does not
undo, and `"no-builtin-memset"` but not another name's string. -/
def libCallShapes : List (String × String × String × Bool) :=
  [("", "", "", true), (" nobuiltin", "", "", false), ("", " nobuiltin", "", false),
   (" nobuiltin", " builtin", "", true), ("", "", " \"no-builtins\"", false),
   ("", " builtin", " \"no-builtins\"", false), ("", "", " \"no-builtin-memset\"", false),
   ("", "", " \"no-builtin-memcpy\"", true)]

-- Every shape elaborates, and so does a call in an unreachable block and a function of another name.
#guard libCallShapes.all fun (d, s, c, _) => wfOk (libCallSrc d s c)
/-- The raw attributes of each shape of `libCallShapes`: the declaration's `nobuiltin`, the call
site's, the caller's. -/
def libCallRaw : List (Bool × List Raw.Attr × List Raw.Attr) :=
  [(false, [], []), (true, [], []), (false, [.enum "nobuiltin"], []), (true, [.enum "builtin"], []),
   (false, [], [.str "no-builtins" none]), (false, [.enum "builtin"], [.str "no-builtins" none]),
   (false, [], [.str "no-builtin-memset" none]), (false, [], [.str "no-builtin-memcpy" none])]
-- Each shape's recognised flag is the classifier's answer on its raw attributes.
#guard libCallShapes.length == libCallRaw.length && (libCallShapes.zip libCallRaw).all
  fun ((_, _, _, rec), (nb, site, caller)) =>
    rec == (Elab.unrecognisedLibCall? caller nb site "memset").isNone
#guard wfOk ((libCallSrc " nobuiltin" "" "").replace "@memset" "@my_memset")
#guard wfOk ("declare ptr @memset(ptr, i32, i64) nobuiltin\n" ++
  "define void @f(ptr %p) {\n  ret void\ndead:\n  %r = call ptr @memset(ptr %p, i32 0, i64 4)\n" ++
  "  ret void\n}\n")
-- The classifier, on the raw attributes.
#guard Elab.unrecognisedLibCall? [] false [] "memset" == none
#guard Elab.unrecognisedLibCall? [] true [] "memset" == some "nobuiltin, and the call site is not builtin"
#guard (Elab.unrecognisedLibCall? [] false [.enum "nobuiltin"] "memset").isSome
#guard Elab.unrecognisedLibCall? [] true [.enum "builtin"] "memset" == none
#guard (Elab.unrecognisedLibCall? [.str "no-builtins" none] false [.enum "builtin"] "memset").isSome
#guard (Elab.unrecognisedLibCall? [.str "no-builtin-memset" none] false [] "memset").isSome
#guard Elab.unrecognisedLibCall? [.str "no-builtin-memcpy" none] false [] "memset" == none

/-! ## Hints and claims among LLVM 23's attributes

The optimisation and instrumentation hints, as Clang 23 writes them (`hot` also on a call site),
are accepted and dropped; `allocalign`, a claim on an allocator's result, is refused. -/

#guard wfOk "define i32 @h(i32 %x) #0 {\n  ret i32 %x\n}\ndefine i32 @main() {\n  \
  %r = call i32 @h(i32 1) #1\n  ret i32 %r\n}\n\
  attributes #0 = { hot noinline nounwind optnone uwtable }\nattributes #1 = { hot }\n"
#guard wfOk "define i32 @d(i32 %x) disable_sanitizer_instrumentation optforfuzzing {\n  \
  ret i32 %x\n}\n"
#guard (elab! "declare void @e() hot disable_sanitizer_instrumentation optforfuzzing").decls[0]!.attrs
  == {}
#guard rejects "declare ptr @aligned_alloc(i64 allocalign, i64)"
  "unsupported attribute allocalign: the result is aligned to the argument or null"
#guard rejects "define ptr @a(i64 allocalign %al) {\n  ret ptr null\n}\n"
  "unsupported attribute allocalign"
-- Not an attribute of LLVM 23: a parse error, as in `LLParser`.
#guard (errOf "declare void @e() mustprogress_dummy").startsWith "line 1:"

/-! ## `allockind` kinds kept at environment sites -/

#guard (elab! "declare ptr @a(i64) allockind(\"alloc,uninitialized\")").decls[0]!.attrs ==
  { allocNew := true }
#guard (elab! "declare ptr @a(i64) allockind(\"alloc,zeroed\")").decls[0]!.attrs ==
  { allocNew := true, allocZeroed := true }
#guard (elab! "declare void @a(ptr allocptr) allockind(\"free\")").decls[0]!.attrs ==
  { allocFree := true }
#guard (elab! "declare ptr @a(ptr allocptr, i64) allockind(\"realloc\")").decls[0]!.attrs ==
  { allocRealloc := true }
#guard (elab! "declare i32 @g(i32) nocreateundeforpoison").decls[0]!.attrs ==
  { noCreatePoison := true }
-- On a definition they stay refused (a check at its return is not made).
#guard rejects "define ptr @a(i64 %n) allockind(\"alloc\") {\n  ret ptr null\n}\n"
  "unsupported attribute allockind on a definition"
#guard rejects "define i32 @a(i32 %n) nocreateundeforpoison {\n  ret i32 %n\n}\n"
  "unsupported attribute nocreateundeforpoison on a definition"

/-! ## The linkage side table -/

#guard (elab! ("@G = global i32 0\n@S = internal global i32 0\n@P = private global i32 0\n" ++
    "define internal void @h() {\n  ret void\n}\ndefine void @g() {\n  ret void\n}\n" ++
    "define private void @k() {\n  ret void\n}\n")) |> fun m =>
  m.localGlobals == [1, 2] && m.localFns == [0, 2]
-- An alias of external linkage names its aliasee.
#guard (elab! "@S = internal global i32 0\n@A = alias i32, ptr @S\n") |> fun m =>
  m.globals.size == 1 && m.localGlobals == []
#guard (elab! "@S = internal global i32 0\n@A = internal alias i32, ptr @S\n").localGlobals == [0]
-- Every alias or ifunc of another linkage names what its aliasee refers to: a `weak` alias, an
-- alias of a `getelementptr`, a chain of aliases in either order, an ifunc's internal resolver;
-- and so do `@llvm.used` and `@llvm.compiler.used`.
#guard ["@A = weak alias i32, ptr @S", "@A = alias i8, getelementptr (i8, ptr @S, i64 0)",
    "@B = alias i32, ptr @A\n@A = internal alias i32, ptr @S",
    "@A = internal alias i32, ptr @S\n@B = alias i32, ptr @A",
    "@llvm.used = appending global [1 x ptr] [ptr @S], section \"llvm.metadata\"",
    "@llvm.compiler.used = appending global [1 x ptr] [ptr @S], section \"llvm.metadata\""].all
  fun x => (elab! ("@S = internal global i32 0\n" ++ x ++ "\n")) |> fun m =>
    m.globals.size == 1 && m.localGlobals == []
#guard (elab! ("define internal ptr @resolve() {\n  ret ptr null\n}\n" ++
    "@f = ifunc void (), ptr @resolve\n")) |> fun m => m.funcs.size == 1 && m.localFns == []
#guard (elab! "define internal ptr @resolve() {\n  ret ptr null\n}\n") |> fun m =>
  m.funcs.size == 1 && m.localFns == [0]
-- An alias of a `getelementptr` of `no_cfi @f` or `dso_local_equivalent @f` names `@f` too.
-- The table is recorded only: the semantics does not read it yet (docs: calls, "Blocks the
-- environment can name").
#guard ["no_cfi", "dso_local_equivalent"].all fun k =>
  (elab! ("define internal void @f() {\n  ret void\n}\n" ++
    "@A = alias i8, getelementptr (i8, ptr " ++ k ++ " @f, i64 0)\n")) |> fun m =>
    m.funcs.size == 1 && m.localFns == []

/-! ## Callee guarantees on definitions and call sites -/

-- `"alloc-family"` on a definition is dropped (no consequence of its own).
#guard (elab! "define ptr @a(i64 %n) \"alloc-family\"=\"malloc\" {\n  ret ptr null\n}\n") |> fun m =>
  m.funcs.size == 1 && m.funcs[0]!.attrs.allocFamily == none
-- `allocsize` on a definition is refused (no check at its return).
#guard rejects "define ptr @a(i64 %n) allocsize(0) {\n  ret ptr null\n}\n"
  "unsupported attribute allocsize on a definition"
-- A call site's `allockind` reaches the call's attributes (`FnAttrs.meet` keeps either side's).
#guard (elab! ("declare ptr @a(i64)\n" ++
    "define ptr @f() {\n  %p = call ptr @a(i64 4) allockind(\"alloc,zeroed\")\n  ret ptr %p\n}\n"))
  |> fun m => m.funcs.size == 1 && match m.funcs[0]!.blocks[0]!.insts with
    | [.call c] => c.attrs.allocNew && c.attrs.allocZeroed
    | _ => false

/-! ## `"alloc-variant-zeroed"` -/

/-- The zeroed variants that `s` names (`Elab.zeroedVariants`), or `["parse error"]`. -/
def zeroedVariantsOf (s : String) : List String :=
  ((parseModule s).toOption.map Elab.zeroedVariants).getD ["parse error"]

-- Accepted on a declaration, a definition, a call site and through an attribute group, under the
-- named assumption `alloc-variant-zeroed` (the report: `Tests/InterpCli/AllocVariant.lean`).
#guard wfOk "declare ptr @m(i64) \"alloc-variant-zeroed\"=\"mz\"\n\
  declare ptr @mz(i64) allockind(\"alloc,zeroed\")\n"
#guard wfOk "define ptr @a(i64 %n) \"alloc-variant-zeroed\"=\"az\" {\n  ret ptr null\n}\n"
#guard wfOk ("declare ptr @m(i64)\ndefine ptr @f() {\n  \
  %p = call ptr @m(i64 4) \"alloc-variant-zeroed\"=\"mz\"\n  ret ptr %p\n}\n")
#guard wfOk ("declare ptr @m(i64) #0\nattributes #0 = { nounwind \
  \"alloc-variant-zeroed\"=\"mz\" }\n")
#guard wfOk ("declare ptr @m(i64)\ndefine ptr @f() {\n  %p = call ptr @m(i64 4) #0\n  \
  ret ptr %p\n}\nattributes #0 = { \"alloc-variant-zeroed\"=\"mz\" }\n")
#guard zeroedVariantsOf ("declare ptr @m(i64) \"alloc-variant-zeroed\"=\"mz\"\n\
  define ptr @f() {\n  %p = call ptr @m(i64 4) \"alloc-variant-zeroed\"=\"mz2\"\n  \
  ret ptr %p\n}\n") == ["mz", "mz2"]
-- Refused when the module defines the variant. A function body under the name must be
-- `allockind("zeroed")` for LLVM's verifier, which the front end refuses on a definition first;
-- `checkZeroedVariants` refuses it where definitions' attributes are assumed (coverage), and an
-- alias or a variable, named on a declaration or on a call site.
def definedVariantSrc : String := "declare ptr @m(i64) \"alloc-variant-zeroed\"=\"mz\"\n\
  define ptr @mz(i64 %n) allockind(\"alloc,zeroed\") {\n  ret ptr null\n}\n"
#guard rejects definedVariantSrc "unsupported attribute allockind on a definition"
#guard match parseModule definedVariantSrc >>= elaborateWith { assumeUnmodelled := true } with
  | .error e => (e.splitOn "unsupported \"alloc-variant-zeroed\"=\"mz\"").length > 1 &&
      (e.splitOn "the module defines @mz").length > 1
  | .ok _ => false
#guard rejects ("declare ptr @m(i64) \"alloc-variant-zeroed\"=\"mz\"\n\
  define ptr @g(i64 %n) {\n  ret ptr null\n}\n@mz = alias ptr (i64), ptr @g\n")
  "the module defines @mz"
#guard rejects ("declare ptr @m(i64)\ndefine ptr @g(i64 %n) {\n  ret ptr null\n}\n\
  @mz = alias ptr (i64), ptr @g\ndefine ptr @f() {\n  \
  %p = call ptr @m(i64 4) \"alloc-variant-zeroed\"=\"mz\"\n  ret ptr %p\n}\n")
  "the module defines @mz"
#guard rejects ("declare ptr @m(i64) \"alloc-variant-zeroed\"=\"mz\"\n\
  @mz = global i64 0\n") "the module defines @mz"
-- LLVM's verifier on a variant the module has (`Verifier.cpp:2473-2501` at `llvmorg-23.1.6`), one
-- guard per rule, as its test `alloc-variant-zeroed.ll` (the negative corpus) writes them; the
-- calling conventions are x86-64's. A call site is checked too, but for its calling convention.
#guard rejects ("declare ptr @c(i64) \"alloc-variant-zeroed\"=\"c_zeroed\" \"alloc-family\"=\"C\"\n\
  declare ptr @c_zeroed(i64)\n")
  "(LLVM: 'alloc-variant-zeroed' must name a function belonging to the same 'alloc-family')"
#guard rejects ("declare ptr @d(i64) \"alloc-variant-zeroed\"=\"d_zeroed\" \"alloc-family\"=\"D\"\n\
  declare ptr @d_zeroed(i64) \"alloc-family\"=\"D\"\n")
  "(LLVM: 'alloc-variant-zeroed' must name a function with 'allockind(\"zeroed\")')"
#guard rejects ("declare ptr @e(i64) \"alloc-variant-zeroed\"=\"e_zeroed\" \"alloc-family\"=\"E\"\n\
  declare ptr @e_zeroed(i64, i64) \"alloc-family\"=\"E\" allockind(\"zeroed\")\n")
  "(LLVM: 'alloc-variant-zeroed' must name a function with the same signature)"
#guard rejects ("declare fastcc ptr @f(i64) \"alloc-variant-zeroed\"=\"f_zeroed\" \
  \"alloc-family\"=\"F\"\ndeclare coldcc ptr @f_zeroed(i64) \"alloc-family\"=\"F\" \
  allockind(\"zeroed\")\n")
  "(LLVM: 'alloc-variant-zeroed' must name a function with the same calling convention)"
#guard rejects ("declare ptr @m(i64)\ndeclare ptr @mz(i64)\ndefine ptr @f() {\n  \
  %p = call ptr @m(i64 4) \"alloc-variant-zeroed\"=\"mz\"\n  ret ptr %p\n}\n")
  "(LLVM: 'alloc-variant-zeroed' must name a function with 'allockind(\"zeroed\")')"
#guard wfOk ("declare ptr @m(i64)\ndeclare coldcc ptr @mz(i64) allockind(\"alloc,zeroed\")\n\
  define ptr @f() {\n  %p = call ptr @m(i64 4) \"alloc-variant-zeroed\"=\"mz\"\n  ret ptr %p\n}\n")
-- An empty value is invalid (LLVM's verifier: the first case of its test
-- `alloc-variant-zeroed.ll`, in the negative corpus).
#guard rejects "declare ptr @a(i64) \"alloc-variant-zeroed\"=\"\"\n"
  "'alloc-variant-zeroed' must not be empty"
#guard Elab.ErrKind.of (errOf "declare ptr @a(i64) \"alloc-variant-zeroed\"\n") == .invalid
-- A module without it is unchanged: no variant, and accepted.
#guard zeroedVariantsOf "declare ptr @m(i64) \"alloc-family\"=\"malloc\"\n" == []
#guard !(rejects ("declare ptr @m(i64) \"alloc-family\"=\"malloc\" \"other\"=\"x\"\n\
  define ptr @f() {\n  %p = call ptr @m(i64 4)\n  ret ptr %p\n}\n") "alloc-variant-zeroed")

end LLVM2Lean.Tests.Frontend.Elab
