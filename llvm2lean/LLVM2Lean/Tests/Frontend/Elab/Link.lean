import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf

/-!
# Tests of the elaborator's link-level rules (`Elab/Module.lean`)

* `!callback` on a definition is `unsupported` (`Elab.checkDefinitionMd`; LangRef
  c46feed:7954-7968: the broker may not inspect or modify its pass-through arguments); on a
  declaration it is dropped, as before (a fact about the environment).
* An alias with an interposable linkage (`weak`, `linkonce`, …) is `unsupported` where used, as
  definitions with those linkages are everywhere (LangRef c46feed:1131-1134); an unused one is not
  read. `weak_odr`/`linkonce_odr` aliases are kept, like `odr` definitions.
* An `unnamed_addr` alias is "only guaranteed to point to the same content" (LangRef
  c46feed:1109-1111): `unsupported` where used, unless its aliasee's address is not observable
  either (an `unnamed_addr` constant or function, `IR.initModule`), directly or through aliases.
* A global of `appending` linkage is `unsupported` (LangRef c46feed:272-281: the linker appends
  the arrays of every module that defines it), but for `@llvm.used` and `@llvm.compiler.used`,
  which are dropped; `@llvm.global_ctors` and `@llvm.global_dtors` stay rejected as code that runs
  before or after `main`.
* Definitions that are not `dso_local` under the `SemanticInterposition` module flag are
  accepted (Clang `-fsemantic-interposition`, the B2 benchmarks); `llvm2lean-run --assumptions`
  lists them (`LLVM2Lean/Tests/InterpCli/Proof.lean`).
-/

namespace LLVM2Lean.Tests.Frontend.Elab.Link

open LLVM2Lean FVM LLVM2Lean.Frontend LLVM2Lean.IR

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

/-! ## `!callback` -/

/-- The shape Clang 23.1.3 writes for `__attribute__((callback(f, a)))` on a defined broker. -/
def broker (kw : String) : String :=
  (if kw == "define" then
    "define i32 @broker(ptr %f, i32 %a) !callback !0 {\n  %r = call i32 %f(i32 %a)\n  ret i32 %r\n}\n"
  else "declare !callback !0 i32 @broker(ptr, i32)\n") ++ "
define internal i32 @cb(i32 %x) {
  ret i32 %x
}
define i32 @main() {
  %r = call i32 @broker(ptr @cb, i32 5)
  ret i32 %r
}
!0 = !{!1}
!1 = !{i64 0, i64 1, i1 false}
"

#guard errOf (broker "define") == "function @broker: unsupported !callback on a definition: the \
  broker may not inspect or modify its pass-through arguments, which the semantics does not \
  check (a violation is UB)"
#guard wfOk (broker "declare")
#guard wfOk ((broker "define").replace " !callback !0" "")

/-! ## Interposable aliases -/

def aliasUse (linkage : String) : String := s!"@g = global i32 7
@a = {linkage} alias i32, ptr @g
define i32 @main() \{
  %v = load i32, ptr @a
  ret i32 %v
}
"

#guard errOf (aliasUse "weak") == "function @main: block %0: instruction %v: unsupported weak \
  linkage of alias @a: the definition may be replaced at link time"
#guard ((errOf (aliasUse "linkonce")).splitOn "unsupported linkonce linkage of alias @a").length == 2
#guard ["", "internal", "private", "weak_odr", "linkonce_odr", "dso_local"].all
  fun l => wfOk (aliasUse l)
-- An unused interposable alias is not read.
#guard wfOk "@g = global i32 7\n@a = weak alias i32, ptr @g\ndefine i32 @main() {\n  ret i32 0\n}\n"
-- A function alias.
#guard ((errOf "define void @h() {\n  ret void\n}\n@f = weak alias void (), ptr @h
define i32 @main() {\n  call void @f()\n  ret i32 0\n}\n").splitOn
  "unsupported weak linkage of alias @f").length == 2

/-! ## `unnamed_addr` aliases -/

def unnamedUse (g a : String) : String := s!"{g}
{a}
define i32 @main() \{
  %c = icmp eq ptr @a, @g
  %r = zext i1 %c to i32
  ret i32 %r
}
"

#guard errOf (unnamedUse "@g = global i32 7" "@a = unnamed_addr alias i32, ptr @g") ==
  "function @main: block %0: instruction %c: unsupported alias @a with unnamed_addr of @g, whose \
  address is observable: the alias may have another address"
#guard ((errOf (unnamedUse "@g = global i32 7" "@a = local_unnamed_addr alias i32, ptr @g")).splitOn
  "with unnamed_addr of @g").length == 2
-- A non-constant `unnamed_addr` global keeps its address (it cannot be merged).
#guard ((errOf (unnamedUse "@g = unnamed_addr global i32 7" "@a = unnamed_addr alias i32, ptr @g")).splitOn
  "with unnamed_addr of @g").length == 2
-- An `unnamed_addr` constant or function: no observable address either way, accepted (comparing
-- the address is `unsupported` at run time, `Mem.unnamedAt`).
#guard wfOk (unnamedUse "@g = unnamed_addr constant i32 7" "@a = unnamed_addr alias i32, ptr @g")
#guard wfOk "define void @g() unnamed_addr {\n  ret void\n}\n@a = unnamed_addr alias void (), ptr @g
define i32 @main() {\n  call void @a()\n  ret i32 0\n}\n"
-- Through an alias: `@b` has the unnamed constant's block, so `@a` may alias it.
#guard wfOk ("@g = unnamed_addr constant i32 7\n@b = alias i32, ptr @g\n" ++
  (unnamedUse "" "@a = unnamed_addr alias i32, ptr @b"))
-- A named alias of anything resolves to its aliasee, as before.
#guard wfOk (unnamedUse "@g = global i32 7" "@a = alias i32, ptr @g")

/-! ## `appending` -/

/-- A module whose global `@arr` has linkage `linkage`, read by `main`. -/
def arrayRead (linkage : String) : String := s!"@arr = {linkage} global [2 x i32] [i32 1, i32 2]
define i32 @main() \{
  %p = getelementptr [2 x i32], ptr @arr, i64 0, i64 1
  %v = load i32, ptr %p
  ret i32 %v
}
"
#guard errOf (arrayRead "appending") == "global @arr: unsupported appending linkage of global: the \
  linker appends the arrays of every module that defines it, so the program's array may hold other \
  modules' elements"
#guard wfOk (arrayRead "internal")
-- Not read, the global is refused all the same: its contents are part of the module's memory.
#guard ((errOf "@arr = appending global [1 x i32] [i32 7]\n").splitOn
  "unsupported appending linkage").length == 2
-- The special variables: `@llvm.used` and `@llvm.compiler.used` dropped, the constructors refused.
#guard wfOk ("@g = global i32 0\n@llvm.used = appending global [1 x ptr] [ptr @g], section " ++
  "\"llvm.metadata\"\n@llvm.compiler.used = appending global [1 x ptr] [ptr @g], section " ++
  "\"llvm.metadata\"\n")
#guard ((errOf ("define void @c() {\n  ret void\n}\n@llvm.global_ctors = appending global " ++
  "[1 x { i32, ptr, ptr }] [{ i32, ptr, ptr } { i32 65535, ptr @c, ptr null }]\n")).splitOn
  "unsupported @llvm.global_ctors").length == 2

/-! ## Comdats

A definition in a comdat the linker may deduplicate (every selection kind but `nodeduplicate`,
LangRef c46feed:1180-1182) may be discarded for another module's: `unsupported` unless `odr` or
local (`private`, `internal`: no other module defines it; LLVM's verifier refuses a private comdat
member only on COFF, `Verifier.cpp:1775-1782`, and the front end reads ELF targets only). -/

#guard ((errOf "$f = comdat any\ndefine i32 @f() comdat {\n  ret i32 1\n}\n").splitOn
  "unsupported function @f in a comdat the linker may deduplicate").length == 2
#guard ((errOf "$c = comdat largest\n@g = global i32 0, comdat($c)\n").splitOn
  "unsupported global @g in a comdat the linker may deduplicate").length == 2
#guard wfOk "$f = comdat any\ndefine linkonce_odr i32 @f() comdat {\n  ret i32 1\n}\n"
#guard wfOk "$g = comdat any\n@g = weak_odr global i32 0, comdat\n"
#guard wfOk "$f = comdat nodeduplicate\ndefine i32 @f() comdat {\n  ret i32 1\n}\n"
-- LLVM's `comdat2.ll` (`corpus/neg/llvm/Verifier/`), rejected only under a COFF triple.
#guard wfOk "$v = comdat any\n@v = private global i32 0, comdat($v)\n"
#guard wfOk "$f = comdat any\ndefine internal i32 @f() comdat {\n  ret i32 1\n}\n"
#guard wfOk "$c = comdat largest\n@g = internal global i32 0, comdat($c)\n"

/-! ## `SemanticInterposition` -/

#guard wfOk "define i32 @f() local_unnamed_addr {\n  ret i32 1\n}
define i32 @main() local_unnamed_addr {\n  %r = tail call i32 @f()\n  ret i32 %r\n}
!llvm.module.flags = !{!0}\n!0 = !{i32 1, !\"SemanticInterposition\", i32 1}\n"

/-- Whether the flag reads as set (`Elab.semanticInterposition`, through `Elab.moduleFlags`) in a
module whose flags are `flags`. -/
def siSet (flags : String) : Bool :=
  (parseModule s!"!llvm.module.flags = !\{!0, !1}\n{flags}").toOption.any Elab.semanticInterposition

#guard siSet "!0 = !{i32 1, !\"SemanticInterposition\", i32 1}\n!1 = !{i32 7, !\"PIC Level\", i32 2}\n"
#guard !siSet "!0 = !{i32 1, !\"SemanticInterposition\", i32 0}\n!1 = !{i32 7, !\"PIC Level\", i32 2}\n"
#guard !siSet "!0 = !{i32 7, !\"PIC Level\", i32 2}\n!1 = !{i32 1, !\"thread-model\", !\"single\"}\n"

end LLVM2Lean.Tests.Frontend.Elab.Link
