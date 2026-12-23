import LLVM2Lean.Tests.Frontend.Common

/-!
# Tests of `LLVM2Lean.Frontend.Parser`

Every poison flag the semantics honours is recorded (docs: reading a module, "Flags and metadata the
parser keeps"), policy-laden constructs are parsed rather than rejected, implicit numbering follows
`LLParser`, and unknown keywords are errors with line numbers.
-/

namespace LLVM2Lean.Tests.Frontend

open LLVM2Lean.Frontend
open LLVM2Lean.Frontend.Raw
open LLVM2Lean.IR (IFlags CastFlags GepFlags)

/-! ## Poison flags

(`samesign`, `disjoint`, `nneg`, `trunc nuw/nsw`, GEP flags; docs: reading a module, "Flags and
metadata the parser keeps") -/

#guard insts (wrap "%x = add nuw nsw i32 %a, 1") ==
  [.bin .add { nuw := true, nsw := true } (.int 32) (.local (.named "a")) (.int 1)]
-- `nsw nuw` is the same instruction as `nuw nsw` (`LLParser.cpp`, `kw_add`).
#guard insts (wrap "%x = add nsw nuw i32 %a, 1") == insts (wrap "%x = add nuw nsw i32 %a, 1")
#guard insts (wrap "%x = or disjoint i32 %a, 8") ==
  [.bin .or { disjoint := true } (.int 32) (.local (.named "a")) (.int 8)]
#guard insts (wrap "%x = udiv exact i32 %a, 4") ==
  [.bin .udiv { exact := true } (.int 32) (.local (.named "a")) (.int 4)]
#guard insts (wrap "%x = icmp samesign ult i32 %a, 100") ==
  [.icmp true .ult (.int 32) (.local (.named "a")) (.int 100)]
#guard insts (wrap "%x = zext nneg i32 %a to i64") ==
  [.cast .zext { nneg := true } {} ⟨.int 32, .local (.named "a")⟩ (.int 64)]
#guard insts (wrap "%x = trunc nuw nsw i64 %w to i32") ==
  [.cast .trunc { nuw := true, nsw := true } {} ⟨.int 64, .local (.named "w")⟩ (.int 32)]
#guard insts (wrap "%x = getelementptr inbounds nuw i8, ptr %p, i64 4") ==
  [.gep { inbounds := true, nuw := true } (.int 8) ⟨.ptr 0, .local (.named "p")⟩
    [⟨.int 64, .int 4⟩]]
#guard insts (wrap "%x = getelementptr nusw i8, ptr %p, i64 4") ==
  [.gep { nusw := true } (.int 8) ⟨.ptr 0, .local (.named "p")⟩ [⟨.int 64, .int 4⟩]]
-- GEP constant expressions with flags and `inrange` (rejected by an earlier front end).
#guard (parse! "@g = global [4 x i32] zeroinitializer
@q = global ptr getelementptr inbounds nuw inrange(-4, 12) ([4 x i32], ptr @g, i64 0, i64 1)"
  ).globals.getLast!.init == some (.gep { inbounds := true, nuw := true } (some (-4, 12))
    (.arr 4 (.int 32)) ⟨.ptr 0, .global (.named "g")⟩ [⟨.int 64, .int 0⟩, ⟨.int 64, .int 1⟩])

/-! ## Metadata attachments the semantics reads -/

def loadMd : List (String × Md) :=
  match (parse! "define i32 @f(ptr %p) {
  %v = load i32, ptr %p, align 4, !range !0, !noundef !1
  ret i32 %v
}
!0 = !{i32 0, i32 10}
!1 = !{}").functions with
  | [f] => match f.body with
    | some [b] => (b.insts.head?.map (·.md)).getD []
    | _ => []
  | _ => []

#guard loadMd == [("range", .ref 0), ("noundef", .ref 1)]
#guard (parse! "!0 = !{i32 0, i32 10}").mdNode? 0 ==
  some (.tuple false [.value ⟨.int 32, .int 0⟩, .value ⟨.int 32, .int 10⟩])

/-! ## Attributes: kept as written, no policy -/

def params (s : String) : List Param :=
  match (parse! s).functions with
  | f :: _ => f.params
  | [] => []

-- `ptr align 16` without `noundef` (rejected in the parser by an earlier front end).
#guard params "declare void @f(ptr align 16)" == [{ ty := .ptr 0, attrs := [.align 16] }]
#guard params "declare void @f(ptr byval(%struct.S) align 8, ptr sret({ i32, i64 }) %r)" ==
  [{ ty := .ptr 0, attrs := [.type "byval" (.named (.named "struct.S")), .align 8] },
   { ty := .ptr 0, attrs := [.type "sret" (.struct false [.int 32, .int 64])],
     name := some (.named "r") }]
#guard params "declare void @f(ptr captures(address, ret: provenance) dereferenceable(8))" ==
  [{ ty := .ptr 0,
     attrs := [.captures [.address] (some [.provenance]), .bytes "dereferenceable" 8] }]
#guard params "declare void @f(i32 range(i32 0, 10), ptr initializes((0, 4), (8, 12)))" ==
  [{ ty := .int 32, attrs := [.range (.int 32) 0 10] },
   { ty := .ptr 0, attrs := [.initializes [(0, 4), (8, 12)]] }]
-- Every `memory(…)` location kind of LLVM 23, stored canonically as LLVM prints it: locations
-- whose kind equals the default are dropped, equal target locations become `target_mem`.
#guard ((parse! "declare void @f() memory(read, argmem: readwrite, inaccessiblemem: write,
    errnomem: none, target_mem0: read, target_mem1: none)").functions.head!.fnAttrs) ==
  [.memory (some .read) [(.argmem, .readwrite), (.inaccessiblemem, .write), (.errnomem, .none),
    (.target_mem1, .none)]]
#guard ((parse! "declare void @f() memory(none, target_mem: read)").functions.head!.fnAttrs) ==
  [.memory none [(.target_mem, .read)]]
-- Attribute groups are resolved at the use.
#guard ((parse! "declare void @f() #0
attributes #0 = { nounwind \"frame-pointer\"=\"all\" memory(none) }").functions.head!.fnAttrs) ==
  [.enum "nounwind", .str "frame-pointer" (some "all"), .memory (some .none) []]
-- The function alignment is moved out of the attribute list, as by LLVM.
#guard ((parse! "define void @f() align 16 { ret void }").functions.head!.align) == some 16

/-! ## Attribute resolution: one attribute per kind, as LLVM's `AttrBuilder`

Expected values are what `opt -S` (LLVM 23.1.3) prints for the same input. -/

def fnAttrsOf (s : String) (i : Nat := 0) : List Attr :=
  ((parse! s).functions[i]?.map (·.fnAttrs)).getD []

-- Within a list the last of a kind wins.
#guard params "declare void @g(ptr align 4 align 8)" == [{ ty := .ptr 0, attrs := [.align 8] }]
#guard params "declare void @h(ptr dereferenceable(4) dereferenceable(16))" ==
  [{ ty := .ptr 0, attrs := [.bytes "dereferenceable" 16] }]
#guard ((parse! "declare range(i32 0, 100) range(i32 0, 2) i32 @k()").functions.head!.retAttrs) ==
  [.range (.int 32) 0 2]
#guard fnAttrsOf "declare void @f() memory(read) memory(none)" == [.memory (some .none) []]
#guard fnAttrsOf "declare void @f() \"a\"=\"1\" \"a\"=\"2\"" == [.str "a" (some "2")]
#guard fnAttrsOf "declare void @f() uwtable uwtable(sync)" == [.uwtable (some "sync")]
-- `nocapture` is `captures(none)`, the same kind as `captures(…)`.
#guard params "declare void @f(ptr nocapture captures(address))" ==
  [{ ty := .ptr 0, attrs := [.captures [.address] none] }]
#guard params "declare void @f(ptr captures(address) nocapture)" ==
  [{ ty := .ptr 0, attrs := [.captures [.none] none] }]
-- Legacy memory keywords are intersected and replace `memory(…)` (`upgradeMemoryAttr`).
#guard fnAttrsOf "declare void @f() memory(none) readonly" == [.memory (some .read) []]
#guard fnAttrsOf "declare void @f() readonly argmemonly" == [.memory none [(.argmem, .read)]]
-- A group is merged on top of the inline attributes: its attributes win, wherever `#0` is.
#guard fnAttrsOf "declare void @g() memory(read) #0
attributes #0 = { memory(none) }" == [.memory (some .none) []]
#guard fnAttrsOf "declare void @h() #0 memory(read)
attributes #0 = { memory(none) }" == [.memory (some .none) []]
#guard fnAttrsOf "declare void @f() #0 readonly
attributes #0 = { memory(argmem: write) }" == [.memory none [(.argmem, .write)]]
-- Groups merge in reference order; a group's own body resolves the same way.
#guard fnAttrsOf "declare void @f() #1 #0
attributes #0 = { memory(none) }
attributes #1 = { memory(read) }" == [.memory (some .none) []]
#guard fnAttrsOf "declare void @f() #0
attributes #0 = { readonly memory(none) }" == [.memory (some .read) []]
-- A redefined group replaces the earlier definition.
#guard fnAttrsOf "define void @f() #0 { ret void }
attributes #0 = { nounwind }
attributes #0 = { noinline }" == [.enum "noinline"]
-- Call sites resolve the same way.
#guard (match insts "define void @g() {
  call void @f() memory(read) #0
  ret void
}
attributes #0 = { memory(none) }" with
  | [.call _ _ c] => c.fnAttrs == [.memory (some .none) []]
  | _ => false)
-- Function alignment: the attribute `align` (inline, last wins, or from a group) wins over a
-- trailing `align` after `section`.
def fnAlign (s : String) : List (Option Nat) := (parse! s).functions.map (·.align)
#guard fnAlign "define void @f() align 8 section \"s\" align 16 { ret void }" == [some 8]
#guard fnAlign "define void @g() align 8 align 16 { ret void }" == [some 16]
#guard fnAlign "define void @f() align 8 #0 { ret void }
attributes #0 = { align=16 }" == [some 16]
#guard fnAlign "define void @f() section \"s\" align 16 { ret void }" == [some 16]

/-! ## Instruction metadata: the last attachment of a kind wins (`setMetadata`) -/

def firstInstMd (s : String) : List (String × Md) :=
  match (parse! s).functions with
  | f :: _ => match f.body with
    | some (b :: _) => (b.insts.head?.map (·.md)).getD []
    | _ => []
  | [] => []

#guard firstInstMd "define i32 @f(ptr %p) {
  %v = load i32, ptr %p, align 4, !range !0, !tbaa !2, !range !1
  ret i32 %v
}
!0 = !{i32 0, i32 10}
!1 = !{i32 0, i32 2}
!2 = !{}" == [("range", .ref 1), ("tbaa", .ref 2)]
-- Globals keep every attachment, as LLVM does.
#guard ((parse! "@g = global i32 0, !foo !0, !foo !1
!0 = !{}
!1 = !{}").globals.head!.md) == [("foo", .ref 0), ("foo", .ref 1)]
-- Repeated named metadata appends.
#guard (parse! "!llvm.ident = !{!0}
!llvm.ident = !{!1}
!0 = !{}
!1 = !{}").namedMd == [("llvm.ident", [.ref 0, .ref 1])]

/-! ## Single flags: each recorded alone -/

#guard insts (wrap "%x = add nsw i32 %a, 1") ==
  [.bin .add { nsw := true } (.int 32) (.local (.named "a")) (.int 1)]
#guard insts (wrap "%x = sub nuw i32 %a, 1") ==
  [.bin .sub { nuw := true } (.int 32) (.local (.named "a")) (.int 1)]
#guard insts (wrap "%x = shl nuw i32 %a, 1") ==
  [.bin .shl { nuw := true } (.int 32) (.local (.named "a")) (.int 1)]
#guard insts (wrap "%x = ashr exact i32 %a, 1") ==
  [.bin .ashr { exact := true } (.int 32) (.local (.named "a")) (.int 1)]
#guard insts (wrap "%x = trunc nuw i64 %w to i32") ==
  [.cast .trunc { nuw := true } {} ⟨.int 64, .local (.named "w")⟩ (.int 32)]
#guard insts (wrap "%x = trunc nsw i64 %w to i32") ==
  [.cast .trunc { nsw := true } {} ⟨.int 64, .local (.named "w")⟩ (.int 32)]
#guard insts (wrap "%x = getelementptr nuw i8, ptr %p, i64 1") ==
  [.gep { nuw := true } (.int 8) ⟨.ptr 0, .local (.named "p")⟩ [⟨.int 64, .int 1⟩]]
#guard insts (wrap "%x = getelementptr inbounds i8, ptr %p, i64 1") ==
  [.gep { inbounds := true } (.int 8) ⟨.ptr 0, .local (.named "p")⟩ [⟨.int 64, .int 1⟩]]
#guard insts (wrap "%x = icmp ult i32 %a, 1") ==
  [.icmp false .ult (.int 32) (.local (.named "a")) (.int 1)]
-- A repeated flag is an error (LLVM: "expected type").
#guard (errorOf (wrap "%y = add nuw nuw i32 %a, 1")).startsWith "line 2: expected a type"
#guard (errorOf (wrap "%y = trunc nsw nsw i64 %w to i32")).startsWith "line 2: expected a type"
#guard (errorOf (wrap "%y = add nsw nuw nuw i32 %a, 1")).startsWith "line 2: expected a type"

/-! ## Checks `LLParser` makes (each input below is rejected by `llvm-as` 23.1.3) -/

-- Redefinitions.
#guard (errorOf "define i32 @f() {\n  %x = add i32 1, 0\n  %x = add i32 2, 0\n  ret i32 %x\n}") ==
  "line 3: redefinition of local value '%x'"
#guard (errorOf "define i32 @f(i32 %x, i32 %x) { ret i32 %x }") ==
  "line 1: redefinition of argument '%x'"
#guard (errorOf "define void @f() {\nentry:\n  br label %a\na:\n  br label %a\na:\n  ret void\n}") ==
  "line 6: redefinition of label '%a'"
#guard (errorOf "define void @f(i32 %a) {\na:\n  ret void\n}") == "line 2: redefinition of label '%a'"
#guard (errorOf "define void @f() { ret void }\ndefine void @f() { ret void }") ==
  "line 2: redefinition of global '@f'"
#guard (errorOf "@g = global i32 0\n@g = global i32 1") == "line 2: redefinition of global '@g'"
#guard (errorOf "@a = global i32 0\n@a = alias i32, ptr @a") == "line 2: redefinition of global '@a'"
#guard (errorOf "$c = comdat any\n$c = comdat largest") == "line 2: redefinition of comdat '$c'"
#guard (errorOf "@1 = global i32 0\n@0 = global i32 0") ==
  "line 2: global expected to be numbered '@2' or greater"
#guard (errorOf "@g = global i32 0, comdat($c)") == "line 1: use of undefined comdat '$c'"
#guard (errorOf "@g = global i32 0, comdat") == "line 1: use of undefined comdat '$g'"
-- `@""` is unnamed: it takes the next number.
#guard ((parse! "@0 = global i8 0\n@\"\" = global i8 1").globals.map (·.name)) == [.num 0, .num 1]
-- Linkage.
#guard (errorOf "@a = private hidden global i32 0") ==
  "line 1: symbol with local linkage must have default visibility"
#guard (errorOf "declare internal void @f()") == "line 1: invalid linkage for function declaration"
#guard (errorOf "@a = appending alias i32, ptr @b") == "line 1: invalid linkage type for alias"
-- Attribute values.
#guard (errorOf "declare void @f() alignstack(3)") ==
  "line 1: stack alignment is not a power of two"
#guard (errorOf "declare range(i32 5, 5) i32 @f()") ==
  "line 1: the range represent the empty set but limits aren't 0!"
#guard (errorOf "declare range(i8 0, 300) i8 @f()") ==
  "line 1: integer is too large for the bit width of specified type"
#guard (errorOf "declare range(float 0, 1) float @f()") == "line 1: the range must have integer type!"
-- `range(iN 0, 0)` is the empty set: accepted (every value is out of range).
#guard ok "declare range(i32 0, 0) i32 @f()"
#guard (errorOf "declare void @f(ptr captures(none, address))") ==
  "line 1: cannot use 'none' with other component"
#guard (errorOf "declare void @f(ptr initializes((8, 4), (0, 2)))") ==
  "line 1: Invalid (unordered or overlapping) range list"
#guard (errorOf "declare void @f(ptr initializes((0, 4), (4, 8)))") ==
  "line 1: Invalid (unordered or overlapping) range list"
#guard (errorOf "declare void @f(float nofpclass(bogus))") ==
  "line 1: expected nofpclass test mask, found 'bogus'"
#guard (errorOf "declare void @f(float nofpclass(0))") == "line 1: invalid mask value for 'nofpclass'"
#guard ok "declare void @f(float nofpclass(nan zero))"
#guard (errorOf "declare void @f() allockind(\"bogus\")") == "line 1: unknown allockind bogus"
#guard (errorOf "declare void @f() denormal_fpenv(frob, (x) y)").startsWith
  "line 1: expected denormal behavior kind"
#guard ((parse! "declare void @f() denormal_fpenv(preservesign|ieee, float: dynamic)"
  ).functions.head!.fnAttrs) == [.denormalFPEnv "preservesign|ieee, float: dynamic"]
#guard (errorOf "declare void @f(ptr dereferenceable(0))") ==
  "line 1: byte count specified must be non-zero"
#guard (errorOf "declare void @f() allocsize(0, 0)") ==
  "line 1: 'allocsize' indices can't refer to the same parameter"
#guard (errorOf "declare void @f() memory(argmem: read, none)") ==
  "line 1: default access kind must be specified first"
#guard (errorOf "attributes #0 = { noundef }") ==
  "line 1: this attribute does not apply to functions: 'noundef'"
-- Atomic orderings and alignment.
#guard (errorOf (wrap "%x = cmpxchg ptr %p, i32 0, i32 1 seq_cst release")) ==
  "line 2: invalid cmpxchg failure ordering"
#guard (errorOf (wrap "%x = cmpxchg ptr %p, i32 0, i32 1 unordered monotonic")) ==
  "line 2: invalid cmpxchg success ordering"
#guard (errorOf (wrap "%x = load atomic i32, ptr %p release, align 4")) ==
  "line 2: atomic load cannot use Release ordering"
#guard (errorOf (wrap "store atomic i32 0, ptr %p acquire, align 4")) ==
  "line 2: atomic store cannot use Acquire ordering"
#guard (errorOf (wrap "%x = load atomic i32, ptr %p seq_cst")) ==
  "line 2: atomic load must have explicit non-zero alignment"
#guard (errorOf (wrap "fence monotonic")) == "line 2: fence cannot be monotonic"
-- `elementwise` (`LangRef c46feed:4314-4334`): parsed on `load atomic` and `store atomic`, and
-- never `seq_cst` (the `atomicrmw` case was accepted before; `llvm-as` 23.1.5 rejects it).
#guard (errorOf (wrap "%x = atomicrmw elementwise add ptr %p, <2 x i32> zeroinitializer seq_cst")) ==
  "line 2: atomicrmw elementwise cannot be sequentially consistent"
#guard (errorOf (wrap "%x = load atomic elementwise <2 x i32>, ptr %p seq_cst, align 8")) ==
  "line 2: load atomic elementwise cannot be sequentially consistent"
#guard (errorOf (wrap "store atomic elementwise <2 x i32> zeroinitializer, ptr %p seq_cst, align 8")) ==
  "line 2: store atomic elementwise cannot be sequentially consistent"
#guard (errorOf (wrap "%x = load atomic volatile elementwise <2 x i32>, ptr %p acquire, align 8")) == ""
#guard (errorOf (wrap "%x = atomicrmw elementwise add ptr %p, <2 x i32> zeroinitializer acquire")) == ""
-- Calls.
#guard (errorOf (wrap "%r = call i32 @g(i32 1, ...)")) ==
  "line 2: unexpected ellipsis in argument list for non-musttail call"
#guard (errorOf (wrap "%r = musttail call i32 @g(i32 1, ...)")) ==
  "line 2: unexpected ellipsis in argument list for musttail call in non-varargs function"
#guard ok "define i32 @f(i32 %a, ...) {\n  %r = musttail call i32 (i32, ...) @f(i32 %a, ...)\n  ret i32 %r\n}"
-- `LLParser.cpp:3363-3365`: a `musttail` call in a variadic function forwards its `...`.
#guard (errorOf "define i32 @f(i32 %a, ...) {\n  %r = musttail call i32 @g(i32 %a)\n  ret i32 %r\n}") ==
  "line 2: expected '...' at end of argument list for musttail call in varargs function"
#guard (errorOf (wrap "call void @g(label %x)")) == "line 2: invalid type for function argument"
-- Debug-info nodes.
#guard (errorOf "!0 = !DILocation(line: 1, line: 2)") ==
  "line 1: field 'line' cannot be specified more than once"

/-! ## Error lines: the line of the entity or token at fault -/

#guard (errorOf "@g = global i32 0\n\n\nfoo bar") == "line 4: expected top-level entity, found 'foo'"
#guard (errorOf "\n@g = global i32 0\n@g = global i32 1\n\n") == "line 3: redefinition of global '@g'"
#guard (errorOf "!0 = !{}\n!0 = !{}\n\n") == "line 2: Metadata id is already used"
#guard (errorOf "%T = type i32\n%T = type i64\n\n@x = global i32 0") == "line 2: redefinition of type"

/-! ## Non-UTF-8 input -/

-- A raw byte 0xFF in a string constant, as LLVM accepts it.
#guard (match parseModuleBytes ("@s = constant [1 x i8] c\"".toUTF8 ++ ⟨#[0xFF]⟩ ++ "\"".toUTF8) with
  | .ok m => m.globals.head!.init == some (.cstring #[0xFF])
  | .error _ => false)

/-! ## Calls -/

def callOf (s : String) : Option (TailKind × Call) :=
  match insts s with
  | [.call k _ c] => some (k, c)
  | _ => none

#guard (callOf (wrap "%r = musttail call i32 %p(i32 %a)")).map (·.1) == some .musttail
-- An indirect call through a pointer (rejected by an earlier front end).
#guard (callOf (wrap "%r = tail call i32 %p(i32 %a)")).map (·.2.callee) ==
  some (.local (.named "p"))
-- A variadic call spells the callee's function type.
#guard (callOf (wrap "%r = call i32 (ptr, ...) @printf(ptr @s, i32 1)")).map (·.2.ty) ==
  some (.fn (.int 32) [.ptr 0] true)
#guard (callOf (wrap "call void @g() [ \"deopt\"(i32 0) ]")).map (·.2.bundles) ==
  some [{ tag := "deopt", inputs := [⟨.int 32, .int 0⟩] }]
#guard (callOf (wrap "%r = call fastcc noundef i32 @g(ptr noundef nonnull %p) #0")).map
  (fun (_, c) => (c.cc, c.retAttrs, (c.args.map (·.attrs)))) ==
  some (some (.named "fastcc"), [.enum "noundef"], [[.enum "noundef", .enum "nonnull"]])

/-! ## Constructs parsed so that the semantics can reject them -/

#guard ok (wrap "%x = load atomic i32, ptr %p seq_cst, align 4")
#guard ok (wrap "%x = atomicrmw add ptr %p, i32 1 syncscope(\"agent\") acq_rel, align 4")
#guard ok (wrap "%x = cmpxchg weak ptr %p, i32 0, i32 1 seq_cst monotonic")
#guard ok (wrap "fence acquire")
#guard ok (wrap "%x = fadd nnan ninf float 1.0, 2.0")
#guard ok "define void @f() {
  callbr void asm \"\", \"r,!i\"(i32 0) to label %a [label %b]
a:
  ret void
b:
  ret void
}"
#guard ok "@a = alias i32, ptr @g
@g = global i32 0
@i = ifunc void (), ptr @r
define ptr @r() { ret ptr null }"
#guard ok "@f = global ptr blockaddress(@h, %bb)
define void @h(ptr %t) {
  indirectbr ptr %t, [label %bb]
bb:
  ret void
}"
-- Multiline globals and initialisers are kept.
#guard (parse! "@t = constant { i32, [2 x i8] }
  { i32 1,
    [2 x i8] c\"ab\" }, align 4").globals.head!.init ==
  some (.struct false [⟨.int 32, .int 1⟩, ⟨.arr 2 (.int 8), .cstring #[97, 98]⟩])

/-! ## Implicit numbering (`LLParser` `PerFunctionState`) -/

def numbering : List (Option Name) × Name :=
  match (parse! "define i32 @f(i32, i32) {
  %3 = add i32 %0, %1
  store i32 %3, ptr null
  br label %5
5:
  ret i32 %3
}").functions with
  | [f] => (f.params.map (·.name), match f.body with | some (b :: _) => b.label | _ => .num 99)
  | _ => ([], .num 99)

-- Unnamed parameters are %0, %1 and the entry block is %2.
#guard numbering == ([some (.num 0), some (.num 1)], .num 2)
#guard (errorOf "define void @f() {\n  %x = store i32 0, ptr null\n  ret void\n}").startsWith
  "line 2: instructions returning void cannot have a name"
#guard (errorOf "define i32 @f() {\n  %3 = add i32 0, 0\n  %2 = add i32 0, 0\n  ret i32 0\n}"
  ).startsWith "line 3: instruction expected to be numbered '%4' or greater"

/-! ## Unknown keywords are errors, never dropped

(docs: reading a module, "From text to a module") -/

#guard (errorOf "define void @f() {\n  ret void\n}\ndefine void @g() frobnicate {\n  ret void\n}"
  ).startsWith "line 4:"
#guard (errorOf (wrap "%x = add nuw exact i32 %a, 1")).startsWith "line 2:"
#guard (errorOf (wrap "%x = icmp sometimes i32 %a, 1")) ==
  "line 2: expected icmp predicate (e.g. 'eq'), found 'sometimes'"
#guard (errorOf (wrap "%x = frobnicate i32 %a")) ==
  "line 2: expected instruction opcode, found 'frobnicate'"
#guard (errorOf "declare void @f(ptr nocapturex)").startsWith "line 1:"
#guard (errorOf "@g = global i32 0, frob").startsWith "line 1: unknown global variable property"
#guard (errorOf "attributes #0 = { nounwind bogus }") ==
  "line 1: unknown attribute 'bogus' in attribute group"
#guard (errorOf "define void @f() {\n  %x = mul i32 1, 2\n  ret void\n}\n@g = global i32 mul (i32 1, i32 2)"
  ).startsWith "line 5: mul constexprs are no longer supported"
-- Syntactic checks LLVM makes in its parser.
#guard (errorOf (wrap "%x = load i32, ptr %p, align 3")) == "line 2: alignment is not a power of two"
#guard (errorOf "declare void @f(void)") == "line 1: void type only allowed for function results"
#guard (errorOf "!0 = !1") == "line 1: expected '{' after '!', found '1'"
#guard (errorOf "!0 = !{}\n!0 = !{}") == "line 2: Metadata id is already used"

/-! ## Performance smoke test: a 2,000-instruction function parses (`#eval`-time). -/

def bigFn (n : Nat) : String :=
  "define i32 @big(i32 %a) {\n" ++
    String.join ((List.range n).map fun i =>
      s!"  %v{i+1} = add nsw i32 {if i == 0 then "%a" else s!"%v{i}"}, {i}\n") ++
    s!"  ret i32 %v{n}\n}\n"

#guard (insts (bigFn 2000)).length == 2000

end LLVM2Lean.Tests.Frontend
