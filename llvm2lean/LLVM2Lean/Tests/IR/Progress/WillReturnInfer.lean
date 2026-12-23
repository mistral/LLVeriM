import LLVM2Lean.Tests.IR.Progress.Detect

/-!
# LLVM's `willreturn` inference, as the semantics reads it

(docs: readings of LangRef, "The two readings of the mustprogress carve-out"; readings of LangRef,
"willreturn inferred past the carve-out")

LLVM 23.1.6's FunctionAttrs marks `willreturn` a `mustprogress` definition that only reads
memory, whatever its callees do, and `-O2` then deletes a call of it
(`corpus/llvm-readings/c04a-mp-transitive-noinline.ll`, the chain `f → g → h` below: `h` spins and
is not `mustprogress`). The semantics follows it on the runs the carve-out's readings disagree on:
the literal reading's violation of an activation LLVM marks `willreturn` is UB (`MPInfViol`,
`LLVM2Lean/Tests/IR/Progress/Undecided.lean` on the Lean chain). `Module.wrInferred` under-approximates the
inference; these are its cases. The interpreter's verdict on the chain stays `timeout`: its detector
judges only the activation at a cycle's lowest depth, here `h`'s, which owes nothing.
-/

namespace LLVM2Lean.Tests.IR.Progress.WillReturnInfer

open LLVM2Lean LLVM2Lean.IR LLVM2Lean.Frontend
open LLVM2Lean.Tests.IR.Progress.Detect (verdict)

/-- The case `corpus/llvm-readings/c04a-mp-transitive-noinline.ll`, `f`'s attributes `fAttrs`, its
linkage `fLink`, an instruction `fExtra` before its call of `g`, and the module's prefix `pre`. -/
def c04a (fAttrs : String := "") (fLink : String := "") (fExtra : String := "")
    (pre : String := "") : String := s!"{pre}
@zero = global i32 0
declare void @ext()
declare void @extRead() memory(read)
define void @h(i32 %x) noinline \{
entry:
  br label %l
l:
  %c = icmp eq i32 %x, 1
  br i1 %c, label %e, label %l
e:
  ret void
}
define void @g() noinline mustprogress \{
  %x = load i32, ptr @zero
  call void @h(i32 %x)
  ret void
}
define {fLink} void @f() noinline mustprogress {fAttrs} \{
  {fExtra}
  call void @g()
  ret void
}
define i32 @main() \{
  call void @f()
  ret i32 0
}"

/-- `Module.wrInferred` of the definition `name` of `src`. -/
def inferred (src name : String) : Option Bool :=
  match elaborateText src with
  | .error _ => none
  | .ok m => (m.funcs.findIdx? (·.name == name)).map m.wrInferred

-- The case as written: `f` and `g` are `mustprogress` and only read; `h` is not
-- `mustprogress`.
#guard inferred (c04a) "f" == some true
#guard inferred (c04a) "g" == some true
#guard inferred (c04a) "h" == some false
-- The interpreter does not see the violation (blamed below the spinning frame): `timeout`.
#guard verdict (c04a) 1000 1000 == "timeout"
-- A call of a declaration whose `memory(...)` allows no write keeps it only reading.
#guard inferred (c04a (fExtra := "call void @extRead()")) "f" == some true
-- What keeps `f` out: `optnone`, which FunctionAttrs skips; a definition that is not exact; a
-- store, even to an `alloca`; a call of a declaration that may write; a volatile load.
#guard inferred (c04a "optnone") "f" == some false
#guard inferred (c04a (fLink := "linkonce_odr")) "f" == some false
#guard inferred (c04a (fLink := "weak_odr")) "f" == some false
#guard inferred (c04a (fExtra := "store i32 1, ptr @zero")) "f" == some false
#guard inferred (c04a (fExtra := "%a = alloca i32\n  store i32 1, ptr %a")) "f" == some false
#guard inferred (c04a (fExtra := "call void @ext()")) "f" == some false
#guard inferred (c04a (fExtra := "%v = load volatile i32, ptr @zero")) "f" == some false
-- `memory(read)` written on `f` suffices, whatever its body.
#guard inferred (c04a "memory(read)" (fExtra := "call void @ext()")) "f" == some true
-- Under the `SemanticInterposition` module flag an external definition is not exact unless it
-- is `dso_local`.
def interposition : String :=
  "!llvm.module.flags = !{!0}\n!0 = !{i32 1, !\"SemanticInterposition\", i32 1}"
/-- Every definition but `f` (linkage `fLink`) `dso_local`, under the flag. -/
def c04aSI (fLink : String) : String :=
  ((c04a (fLink := fLink) (pre := interposition)).replace "define void @h" "define dso_local void @h"
    ).replace "define void @g" "define dso_local void @g"
#guard inferred (c04aSI "") "f" == some false
#guard inferred (c04aSI "dso_local") "f" == some true
#guard inferred (c04aSI "internal") "f" == some true
-- `g` interposable: `f` calls a definition LLVM does not analyse, so it is out too.
#guard inferred (c04a (fLink := "dso_local") (pre := interposition)) "f" == some false
-- `f` not `mustprogress`: nothing to infer from.
#guard inferred ((c04a).replace "@f() noinline mustprogress" "@f() noinline") "f" == some false

end LLVM2Lean.Tests.IR.Progress.WillReturnInfer
