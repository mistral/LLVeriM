import LLVM2Lean.IR.Sem.Eh
import LLVM2Lean.Tests.IR.Sem.EndToEnd
import LLVM2Lean.IR.Sem.Harness

/-!
# Tests for the C++ exception runtime (`LLVM2Lean/IR/Sem/Eh.lean`)

Unit checks of the runtime functions, the selectors and the catch matching, then whole programs:
C++ compiled with `clang++ --target=x86_64-unknown-linux-gnu -nostdlibinc -nostdinc++ -std=c++17
-fno-rtti -O0 -Xclang -disable-O0-optnone -S -emit-llvm` and `opt -passes=mem2reg` (Clang/LLVM
22.1, Homebrew), inlined without comments and string attributes. llubi has no exceptions (docs:
limits, "What llubi does not check"), so each expected result is the exit status of the same program
compiled natively (`clang++ -std=c++17 -O0`, macOS arm64, libc++abi), stated with the program.
-/

namespace LLVM2Lean.Tests.IR.Sem.Eh

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend LLVM2Lean.IR.Harness
open LLVM2Lean.Tests.IR.Sem.EndToEnd (runText result)
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## Dispatch by declaration -/

#guard Eh.Fn.ofName? "__cxa_throw" == some .throw_
#guard Eh.Fn.ofName? "__cxa_end_catch" == some .endCatch
#guard Eh.Fn.ofName? "__gxx_personality_v0" == none
#guard Eh.Fn.ofDecl? { name := "__cxa_begin_catch", ty := ⟨[.ptr], .ptr, false⟩ } ==
  some .beginCatch
-- The name at another type is not the built-in.
#guard Eh.Fn.ofDecl? { name := "__cxa_begin_catch", ty := ⟨[.ptr], .void, false⟩ } == none

/-! ## Catch matching on type-info globals -/

/-- Type-info globals as Clang emits them: the runtime library's (external) and the module's
(`{ vtable + 16, name }`, a base after the name for `__si_class_type_info`). -/
def tiSrc : String := "
@_ZTIi = external constant ptr
@_ZTId = external constant ptr
@_ZTIPi = external constant ptr
@_ZTIPv = external constant ptr
@_ZTIDn = external constant ptr
@_ZTVN10__cxxabiv117__class_type_infoE = external global [0 x ptr]
@_ZTVN10__cxxabiv120__si_class_type_infoE = external global [0 x ptr]
@_ZTVN10__cxxabiv116__enum_type_infoE = external global [0 x ptr]
@_ZTS1A = constant [3 x i8] c\"1A\\00\"
@_ZTS1B = constant [3 x i8] c\"1B\\00\"
@_ZTS1D = constant [3 x i8] c\"1D\\00\"
@_ZTS1E = constant [3 x i8] c\"1E\\00\"
@_ZTI1A = constant { ptr, ptr } { ptr getelementptr inbounds (ptr, ptr @_ZTVN10__cxxabiv117__class_type_infoE, i64 2), ptr @_ZTS1A }
@_ZTI1B = constant { ptr, ptr } { ptr getelementptr inbounds (ptr, ptr @_ZTVN10__cxxabiv117__class_type_infoE, i64 2), ptr @_ZTS1B }
@_ZTI1D = constant { ptr, ptr, ptr } { ptr getelementptr inbounds (ptr, ptr @_ZTVN10__cxxabiv120__si_class_type_infoE, i64 2), ptr @_ZTS1D, ptr @_ZTI1A }
@_ZTI1E = constant { ptr, ptr } { ptr getelementptr inbounds (ptr, ptr @_ZTVN10__cxxabiv116__enum_type_infoE, i64 2), ptr @_ZTS1E }
@x = global i32 0
"

def tiMod : Module := (elaborateText tiSrc).toOption.getD default

/-- The id of the global named `n`. -/
def gid (n : String) : GlobalId := (tiMod.globals.findIdx? (·.name == n)).getD 1000

/-- Whether handler `h` catches thrown `t`: `some b`, or `none` if that is `unsupported`. -/
def catches? (h t : String) : Option Bool :=
  match res (Eh.catches tiMod (gid h) (gid t)) with
  | some (.ok b) => some b
  | _ => none

#guard tiMod.globals.size == 17
#guard Eh.mangledType? tiMod (gid "_ZTIPi") == some "Pi"
#guard Eh.typeInfoVtable? tiMod (gid "_ZTI1D") == some "_ZTVN10__cxxabiv120__si_class_type_infoE"
#guard Eh.typeInfoVtable? tiMod (gid "_ZTIi") == none
-- The same type-info: a match.
#guard catches? "_ZTIi" "_ZTIi" == some true
#guard catches? "_ZTI1D" "_ZTI1D" == some true
-- A fundamental handler, or a fundamental exception other than `nullptr_t`: exact only.
#guard catches? "_ZTId" "_ZTIi" == some false
#guard catches? "_ZTI1A" "_ZTIi" == some false
#guard catches? "_ZTIPv" "_ZTIi" == some false
#guard catches? "_ZTIi" "_ZTI1A" == some false
#guard catches? "_ZTIDn" "_ZTIPi" == some false
-- A class without bases, or an enumeration, is caught only by its own handler.
#guard catches? "_ZTI1B" "_ZTI1A" == some false
#guard catches? "_ZTIPv" "_ZTI1A" == some false
#guard catches? "_ZTI1E" "_ZTIi" == some false
#guard catches? "_ZTIi" "_ZTI1E" == some false
-- Derived-to-base and pointer conversions need what is not modelled: `unsupported`.
#guard catches? "_ZTI1A" "_ZTI1D" == none
#guard catches? "_ZTI1B" "_ZTI1D" == none
#guard catches? "_ZTIPv" "_ZTIPi" == none
#guard catches? "_ZTIPi" "_ZTIDn" == none
-- A global that is not an Itanium type-info: only identity is known.
#guard catches? "x" "_ZTIi" == none
#guard catches? "x" "x" == some true

-- The theorems on instances.
example : Eh.catches tiMod (gid "_ZTI1D") (gid "_ZTI1D") = pure true := Eh.catches_self _ _
example : Eh.typeSel (gid "_ZTIi") ≠ Eh.catchAllSel := Eh.typeSel_ne_catchAll _
example (g : GlobalId) (h : Eh.typeSel g = Eh.typeSel 3) : g = 3 := Eh.typeSel_inj h

/-! ## The runtime functions -/

/-- The type-info pointer of global `n` (after `initModule tiMod`). -/
def ti (n : String) : M Val := do return .ptr (.val ((← getAddrs).globals[gid n]!))

/-- Allocate an exception holding the `i32` 42 and throw it as an `int`: the thrown value and the
payload `__cxa_throw` unwinds with. -/
def throw42 : M (Val × Val) := do
  initModule tiMod
  let obj ← Eh.allocate 4
  memWrite (·.store (.int 32) (← obj.asPtr) (.int 32 (.val 42)) 4)
  return (obj, ← Eh.throw_ obj (← ti "_ZTIi") Eh.nullV)

/-- The `i32` an exception holds. -/
def held (p : Val) : M Val := do memRead (·.load (.int 32) (← p.asPtr) 4)

/-- A landing pad with these clauses. -/
def pad (cleanup : Bool) (cs : List String) : LandingPad := ⟨cleanup, cs.map (.typeinfo ∘ gid)⟩

-- `__cxa_throw` unwinds with `{obj, 0}`.
#guard value? (do let (obj, e) ← throw42; return e == Eh.payload obj 0) == some true
-- The first matching clause selects, with `typeSel`, which is what `llvm.eh.typeid.for` returns.
#guard value? (do
  let (obj, e) ← throw42
  let r ← Eh.landing? tiMod (pad false ["_ZTId", "_ZTIi", "_ZTIi"]) e
  let sel ← Eh.typeidFor (← ti "_ZTIi")
  return (r == some (Eh.payload obj (Eh.typeSel (gid "_ZTIi"))),
          sel == .int 32 (.val (BitVec.ofNat 32 (Eh.typeSel (gid "_ZTIi")))))) == some (true, true)
-- No matching clause: a cleanup is entered with selector 0, any other pad is not entered.
#guard value? (do
  let (obj, e) ← throw42
  return ((← Eh.landing? tiMod (pad true ["_ZTId"]) e) == some (Eh.payload obj 0),
          (← Eh.landing? tiMod (pad false ["_ZTId"]) e).isNone)) == some (true, true)
#guard value? (do
  let (obj, e) ← throw42
  return (← Eh.landing? tiMod ⟨false, [.all]⟩ e) == some (Eh.payload obj Eh.catchAllSel)) ==
  some true
-- Catch it: the handler binds the thrown value; `__cxa_end_catch` frees it, so a later read is UB.
#guard value? (do
  let (_, e) ← throw42
  let some (.agg [exn, _]) ← Eh.landing? tiMod (pad false ["_ZTIi"]) e | return none
  let x ← Eh.beginCatch exn
  let v ← held x
  Eh.endCatch
  return some v) == some (some (.int 32 (.val 42)))
#guard isUB (do
  let (obj, _) ← throw42
  discard <| Eh.beginCatch obj
  Eh.endCatch
  held obj)
-- `St.eh` is a stack: two caught exceptions end innermost first.
#guard value? (do
  let (a, _) ← throw42
  let b ← Eh.allocate 4
  discard <| Eh.throw_ b (← ti "_ZTId") Eh.nullV
  discard <| Eh.beginCatch a
  discard <| Eh.beginCatch b
  let both := (← get).eh == [← b.asPtr, ← a.asPtr].filterMap (fun | .val q => some q | _ => none)
  Eh.endCatch
  let aAlive ← held a
  Eh.endCatch
  return (both, aAlive, (← get).eh.isEmpty)) == some (true, .int 32 (.val 42), true)
-- `__cxa_end_catch` without a caught exception, catching twice, deleting the thrown value.
#guard isUB (do discard throw42; Eh.endCatch)
#guard isUnsupported (do
  let (obj, _) ← throw42
  discard <| Eh.beginCatch obj
  Eh.beginCatch obj)
#guard isUB (do let (obj, _) ← throw42; memWrite (·.free .new (← obj.asPtr)))
-- `__cxa_throw` takes a type-info global; an exception is thrown once.
#guard isUB (do initModule tiMod; let o ← Eh.allocate 4; Eh.throw_ o o Eh.nullV)
#guard isUB (do let (obj, _) ← throw42; Eh.throw_ obj (← ti "_ZTIi") Eh.nullV)
-- `__cxa_free_exception` of an exception never thrown; of a thrown one is UB.
#guard value? (do initModule tiMod; let o ← Eh.allocate 4; Eh.free o) == some ()
#guard isUB (do let (obj, _) ← throw42; Eh.free obj)
-- The allocation's internal choice: failure calls `std::terminate`.
#guard (res (do initModule tiMod; Eh.allocate 4) ⟨fun _ => 1, fun _ => 0⟩).any (· matches .error .trap)
-- A pointer handler binds the thrown pointer itself.
#guard value? (do
  initModule tiMod
  let obj ← Eh.allocate 8
  let p ← ti "_ZTId"
  memWrite (·.store .ptr (← obj.asPtr) p 8)
  let e ← Eh.throw_ obj (← ti "_ZTIPi") Eh.nullV
  discard <| Eh.landing? tiMod (pad false ["_ZTIPi"]) e
  return (← Eh.beginCatch obj) == p) == some true

/-! ## Programs -/

/-- How a run of `main` ends, when it ends with an outcome. -/
def ends (src : String) (p : Outcome → Bool) : Bool :=
  match runText src "main" with
  | .ok (.error o) => p o
  | _ => false

/-- an exact-type catch of the thrown `int`.

```cpp
int main() { try { throw 42; } catch (int x) { return x; } return 0; }
```
Native: 42. -/
def basic : String := "
@_ZTIi = external constant ptr
define dso_local noundef i32 @main() #0 personality ptr @__gxx_personality_v0 {
  %1 = call ptr @__cxa_allocate_exception(i64 4) #2
  store i32 42, ptr %1, align 16
  invoke void @__cxa_throw(ptr %1, ptr @_ZTIi, ptr null) #3
          to label %17 unwind label %2
2:
  %3 = landingpad { ptr, i32 }
          catch ptr @_ZTIi
  %4 = extractvalue { ptr, i32 } %3, 0
  %5 = extractvalue { ptr, i32 } %3, 1
  br label %6
6:
  %7 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTIi) #2
  %8 = icmp eq i32 %5, %7
  br i1 %8, label %9, label %14
9:
  %10 = call ptr @__cxa_begin_catch(ptr %4) #2
  %11 = load i32, ptr %10, align 4
  call void @__cxa_end_catch() #2
  br label %13
12:
  store i32 0, ptr poison, align 4
  br label %13
13:
  ret i32 %11
14:
  %15 = insertvalue { ptr, i32 } poison, ptr %4, 0
  %16 = insertvalue { ptr, i32 } %15, i32 %5, 1
  resume { ptr, i32 } %16
17:
  unreachable
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
declare i32 @__gxx_personality_v0(...)
declare i32 @llvm.eh.typeid.for.p0(ptr) #1
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
attributes #0 = { mustprogress noinline norecurse uwtable }
attributes #1 = { nounwind memory(none) }
attributes #2 = { nounwind }
attributes #3 = { noreturn }
!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"Homebrew clang version 23.1.3\"}
"

#guard result (runText basic "main") == "42"

/-- a `catch (double)` does not match an `int`: the pad is not entered, the outer `catch (int)` is.

```cpp
int g() { throw 7; }
int f() { try { return g(); } catch (double d) { return 1; } }
int main() { try { return f(); } catch (int x) { return x; } }
```
Native: 7. -/
def wrongType : String := "
@_ZTIi = external constant ptr
@_ZTId = external constant ptr
define dso_local noundef i32 @_Z1gv() #0 {
  %1 = call ptr @__cxa_allocate_exception(i64 4) #4
  store i32 7, ptr %1, align 16
  call void @__cxa_throw(ptr %1, ptr @_ZTIi, ptr null) #5
  unreachable
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
define dso_local noundef i32 @_Z1fv() #0 personality ptr @__gxx_personality_v0 {
  %1 = invoke noundef i32 @_Z1gv()
          to label %2 unwind label %3
2:
  br label %14
3:
  %4 = landingpad { ptr, i32 }
          catch ptr @_ZTId
  %5 = extractvalue { ptr, i32 } %4, 0
  %6 = extractvalue { ptr, i32 } %4, 1
  br label %7
7:
  %8 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTId) #4
  %9 = icmp eq i32 %6, %8
  br i1 %9, label %10, label %15
10:
  %11 = call ptr @__cxa_begin_catch(ptr %5) #4
  %12 = load double, ptr %11, align 8
  call void @__cxa_end_catch() #4
  br label %14
13:
  call void @llvm.trap()
  unreachable
14:
  %.0 = phi i32 [ %1, %2 ], [ 1, %10 ]
  ret i32 %.0
15:
  %16 = insertvalue { ptr, i32 } poison, ptr %5, 0
  %17 = insertvalue { ptr, i32 } %16, i32 %6, 1
  resume { ptr, i32 } %17
}
declare i32 @__gxx_personality_v0(...)
declare i32 @llvm.eh.typeid.for.p0(ptr) #1
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
declare void @llvm.trap() #2
define dso_local noundef i32 @main() #3 personality ptr @__gxx_personality_v0 {
  %1 = invoke noundef i32 @_Z1fv()
          to label %2 unwind label %3
2:
  br label %13
3:
  %4 = landingpad { ptr, i32 }
          catch ptr @_ZTIi
  %5 = extractvalue { ptr, i32 } %4, 0
  %6 = extractvalue { ptr, i32 } %4, 1
  br label %7
7:
  %8 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTIi) #4
  %9 = icmp eq i32 %6, %8
  br i1 %9, label %10, label %14
10:
  %11 = call ptr @__cxa_begin_catch(ptr %5) #4
  %12 = load i32, ptr %11, align 4
  call void @__cxa_end_catch() #4
  br label %13
13:
  %.0 = phi i32 [ %1, %2 ], [ %12, %10 ]
  ret i32 %.0
14:
  %15 = insertvalue { ptr, i32 } poison, ptr %5, 0
  %16 = insertvalue { ptr, i32 } %15, i32 %6, 1
  resume { ptr, i32 } %16
}
attributes #0 = { mustprogress noinline uwtable }
attributes #1 = { nounwind memory(none) }
attributes #2 = { cold noreturn nounwind memory(inaccessiblemem: write) }
attributes #3 = { mustprogress noinline norecurse uwtable }
attributes #4 = { nounwind }
attributes #5 = { noreturn }
!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"Homebrew clang version 23.1.3\"}
"

#guard result (runText wrongType "main") == "7"

/-- `catch (...)`.

```cpp
int g(int n) { if (n > 0) throw n; return 0; }
int main() { try { return g(3); } catch (...) { return 3; } }
```
Native: 3. -/
def catchAll : String := "
@_ZTIi = external constant ptr
define dso_local noundef i32 @_Z1gi(i32 noundef %0) #0 {
  %2 = icmp sgt i32 %0, 0
  br i1 %2, label %3, label %5
3:
  %4 = call ptr @__cxa_allocate_exception(i64 4) #2
  store i32 %0, ptr %4, align 16
  call void @__cxa_throw(ptr %4, ptr @_ZTIi, ptr null) #3
  unreachable
5:
  ret i32 0
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
define dso_local noundef i32 @main() #1 personality ptr @__gxx_personality_v0 {
  %1 = invoke noundef i32 @_Z1gi(i32 noundef 3)
          to label %2 unwind label %3
2:
  br label %9
3:
  %4 = landingpad { ptr, i32 }
          catch ptr null
  %5 = extractvalue { ptr, i32 } %4, 0
  %6 = extractvalue { ptr, i32 } %4, 1
  br label %7
7:
  %8 = call ptr @__cxa_begin_catch(ptr %5) #2
  call void @__cxa_end_catch()
  br label %9
9:
  %.0 = phi i32 [ %1, %2 ], [ 3, %7 ]
  ret i32 %.0
}
declare i32 @__gxx_personality_v0(...)
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
attributes #0 = { mustprogress noinline uwtable }
attributes #1 = { mustprogress noinline norecurse uwtable }
attributes #2 = { nounwind }
attributes #3 = { noreturn }
!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"Homebrew clang version 23.1.3\"}
"

#guard result (runText catchAll "main") == "3"

/-- one landing pad with three typed clauses: the selector is compared with `llvm.eh.typeid.for` of each.

```cpp
int g(int k) { if (k) throw 2.5; throw 'c'; }
int h(int k) { try { return g(k); } catch (int) { return 1; } catch (double) { return 2; } catch (char) { return 3; } }
int main() { return 10 * h(1) + h(0); }
```
Native: 23. -/
def twoClauses : String := "
@_ZTId = external constant ptr
@_ZTIc = external constant ptr
@_ZTIi = external constant ptr
define dso_local noundef i32 @_Z1gi(i32 noundef %0) #0 {
  %2 = icmp ne i32 %0, 0
  br i1 %2, label %3, label %5
3:
  %4 = call ptr @__cxa_allocate_exception(i64 8) #4
  store double 2.500000e+00, ptr %4, align 16
  call void @__cxa_throw(ptr %4, ptr @_ZTId, ptr null) #5
  unreachable
5:
  %6 = call ptr @__cxa_allocate_exception(i64 1) #4
  store i8 99, ptr %6, align 16
  call void @__cxa_throw(ptr %6, ptr @_ZTIc, ptr null) #5
  unreachable
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
define dso_local noundef i32 @_Z1hi(i32 noundef %0) #0 personality ptr @__gxx_personality_v0 {
  %2 = invoke noundef i32 @_Z1gi(i32 noundef %0)
          to label %3 unwind label %4
3:
  br label %27
4:
  %5 = landingpad { ptr, i32 }
          catch ptr @_ZTIi
          catch ptr @_ZTId
          catch ptr @_ZTIc
  %6 = extractvalue { ptr, i32 } %5, 0
  %7 = extractvalue { ptr, i32 } %5, 1
  br label %8
8:
  %9 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTIi) #4
  %10 = icmp eq i32 %7, %9
  br i1 %10, label %11, label %14
11:
  %12 = call ptr @__cxa_begin_catch(ptr %6) #4
  %13 = load i32, ptr %12, align 4
  call void @__cxa_end_catch() #4
  br label %27
14:
  %15 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTId) #4
  %16 = icmp eq i32 %7, %15
  br i1 %16, label %17, label %20
17:
  %18 = call ptr @__cxa_begin_catch(ptr %6) #4
  %19 = load double, ptr %18, align 8
  call void @__cxa_end_catch() #4
  br label %27
20:
  %21 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTIc) #4
  %22 = icmp eq i32 %7, %21
  br i1 %22, label %23, label %28
23:
  %24 = call ptr @__cxa_begin_catch(ptr %6) #4
  %25 = load i8, ptr %24, align 1
  call void @__cxa_end_catch() #4
  br label %27
26:
  call void @llvm.trap()
  unreachable
27:
  %.0 = phi i32 [ %2, %3 ], [ 1, %11 ], [ 2, %17 ], [ 3, %23 ]
  ret i32 %.0
28:
  %29 = insertvalue { ptr, i32 } poison, ptr %6, 0
  %30 = insertvalue { ptr, i32 } %29, i32 %7, 1
  resume { ptr, i32 } %30
}
declare i32 @__gxx_personality_v0(...)
declare i32 @llvm.eh.typeid.for.p0(ptr) #1
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
declare void @llvm.trap() #2
define dso_local noundef i32 @main() #3 {
  %1 = call noundef i32 @_Z1hi(i32 noundef 1)
  %2 = mul nsw i32 10, %1
  %3 = call noundef i32 @_Z1hi(i32 noundef 0)
  %4 = add nsw i32 %2, %3
  ret i32 %4
}
attributes #0 = { mustprogress noinline uwtable }
attributes #1 = { nounwind memory(none) }
attributes #2 = { cold noreturn nounwind memory(inaccessiblemem: write) }
attributes #3 = { mustprogress noinline norecurse uwtable }
attributes #4 = { nounwind }
attributes #5 = { noreturn }
!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"Homebrew clang version 23.1.3\"}
"

#guard result (runText twoClauses "main") == "23"

/-- nested `try`s: a throw from inside a handler ends the caught exception in a cleanup pad (`__cxa_end_catch`) before the outer handler catches the new one.

```cpp
int g(int n) { throw n; }
int main() {
  int r = 0;
  try { try { g(1); } catch (int a) { try { g(2); } catch (int b) { r = 10 * a + b; } g(r + 30); } }
  catch (int c) { return c; }
  return 0;
}
```
Native: 42. -/
def nested : String := "
@_ZTIi = external constant ptr
define dso_local noundef i32 @_Z1gi(i32 noundef %0) #0 {
  %2 = call ptr @__cxa_allocate_exception(i64 4) #3
  store i32 %0, ptr %2, align 16
  call void @__cxa_throw(ptr %2, ptr @_ZTIi, ptr null) #4
  unreachable
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
define dso_local noundef i32 @main() #1 personality ptr @__gxx_personality_v0 {
  %1 = invoke noundef i32 @_Z1gi(i32 noundef 1)
          to label %2 unwind label %3
2:
  br label %31
3:
  %4 = landingpad { ptr, i32 }
          catch ptr @_ZTIi
  %5 = extractvalue { ptr, i32 } %4, 0
  %6 = extractvalue { ptr, i32 } %4, 1
  br label %7
7:
  %8 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTIi) #3
  %9 = icmp eq i32 %6, %8
  br i1 %9, label %10, label %37
10:
  %11 = call ptr @__cxa_begin_catch(ptr %5) #3
  %12 = load i32, ptr %11, align 4
  %13 = invoke noundef i32 @_Z1gi(i32 noundef 2)
          to label %14 unwind label %15
14:
  br label %27
15:
  %16 = landingpad { ptr, i32 }
          cleanup
          catch ptr @_ZTIi
  %17 = extractvalue { ptr, i32 } %16, 0
  %18 = extractvalue { ptr, i32 } %16, 1
  br label %19
19:
  %20 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTIi) #3
  %21 = icmp eq i32 %18, %20
  br i1 %21, label %22, label %36
22:
  %23 = call ptr @__cxa_begin_catch(ptr %17) #3
  %24 = load i32, ptr %23, align 4
  %25 = mul nsw i32 10, %12
  %26 = add nsw i32 %25, %24
  call void @__cxa_end_catch() #3
  br label %27
27:
  %.01 = phi i32 [ 0, %14 ], [ %26, %22 ]
  %28 = add nsw i32 %.01, 30
  %29 = invoke noundef i32 @_Z1gi(i32 noundef %28)
          to label %30 unwind label %32
30:
  call void @__cxa_end_catch() #3
  br label %31
31:
  br label %43
32:
  %33 = landingpad { ptr, i32 }
          cleanup
          catch ptr @_ZTIi
  %34 = extractvalue { ptr, i32 } %33, 0
  %35 = extractvalue { ptr, i32 } %33, 1
  br label %36
36:
  %.14 = phi i32 [ %35, %32 ], [ %18, %19 ]
  %.1 = phi ptr [ %34, %32 ], [ %17, %19 ]
  call void @__cxa_end_catch() #3
  br label %37
37:
  %.03 = phi i32 [ %.14, %36 ], [ %6, %7 ]
  %.02 = phi ptr [ %.1, %36 ], [ %5, %7 ]
  %38 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTIi) #3
  %39 = icmp eq i32 %.03, %38
  br i1 %39, label %40, label %45
40:
  %41 = call ptr @__cxa_begin_catch(ptr %.02) #3
  %42 = load i32, ptr %41, align 4
  call void @__cxa_end_catch() #3
  br label %44
43:
  br label %44
44:
  %.0 = phi i32 [ 0, %43 ], [ %42, %40 ]
  ret i32 %.0
45:
  %46 = insertvalue { ptr, i32 } poison, ptr %.02, 0
  %47 = insertvalue { ptr, i32 } %46, i32 %.03, 1
  resume { ptr, i32 } %47
}
declare i32 @__gxx_personality_v0(...)
declare i32 @llvm.eh.typeid.for.p0(ptr) #2
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
attributes #0 = { mustprogress noinline uwtable }
attributes #1 = { mustprogress noinline norecurse uwtable }
attributes #2 = { nounwind memory(none) }
attributes #3 = { nounwind }
attributes #4 = { noreturn }
!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"Homebrew clang version 23.1.3\"}
"

#guard result (runText nested "main") == "42"

/-- a throw through a frame with a destructor: its cleanup pad runs `~D` and resumes.

```cpp
int counter = 0;
struct D { ~D() { counter += 5; } };
void g() { throw 1; }
void f() { D d; g(); }
int main() { try { f(); } catch (int x) { return counter + x; } return 0; }
```
Native: 6. -/
def cleanup : String := "
%struct.D = type { i8 }
$_ZN1DD2Ev = comdat any
@counter = dso_local global i32 0, align 4
@_ZTIi = external constant ptr
define dso_local void @_Z1gv() #0 {
  %1 = call ptr @__cxa_allocate_exception(i64 4) #4
  store i32 1, ptr %1, align 16
  call void @__cxa_throw(ptr %1, ptr @_ZTIi, ptr null) #5
  unreachable
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
define dso_local void @_Z1fv() #0 personality ptr @__gxx_personality_v0 {
  %1 = alloca %struct.D, align 1
  invoke void @_Z1gv()
          to label %2 unwind label %3
2:
  call void @_ZN1DD2Ev(ptr noundef nonnull align 1 dereferenceable(1) %1) #4
  ret void
3:
  %4 = landingpad { ptr, i32 }
          cleanup
  %5 = extractvalue { ptr, i32 } %4, 0
  %6 = extractvalue { ptr, i32 } %4, 1
  call void @_ZN1DD2Ev(ptr noundef nonnull align 1 dereferenceable(1) %1) #4
  br label %7
7:
  %8 = insertvalue { ptr, i32 } poison, ptr %5, 0
  %9 = insertvalue { ptr, i32 } %8, i32 %6, 1
  resume { ptr, i32 } %9
}
declare i32 @__gxx_personality_v0(...)
define linkonce_odr dso_local void @_ZN1DD2Ev(ptr noundef nonnull align 1 dereferenceable(1) %0) unnamed_addr #1 comdat align 2 {
  %2 = load i32, ptr @counter, align 4
  %3 = add nsw i32 %2, 5
  store i32 %3, ptr @counter, align 4
  ret void
}
define dso_local noundef i32 @main() #2 personality ptr @__gxx_personality_v0 {
  invoke void @_Z1fv()
          to label %1 unwind label %2
1:
  br label %14
2:
  %3 = landingpad { ptr, i32 }
          catch ptr @_ZTIi
  %4 = extractvalue { ptr, i32 } %3, 0
  %5 = extractvalue { ptr, i32 } %3, 1
  br label %6
6:
  %7 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTIi) #4
  %8 = icmp eq i32 %5, %7
  br i1 %8, label %9, label %16
9:
  %10 = call ptr @__cxa_begin_catch(ptr %4) #4
  %11 = load i32, ptr %10, align 4
  %12 = load i32, ptr @counter, align 4
  %13 = add nsw i32 %12, %11
  call void @__cxa_end_catch() #4
  br label %15
14:
  br label %15
15:
  %.0 = phi i32 [ 0, %14 ], [ %13, %9 ]
  ret i32 %.0
16:
  %17 = insertvalue { ptr, i32 } poison, ptr %4, 0
  %18 = insertvalue { ptr, i32 } %17, i32 %5, 1
  resume { ptr, i32 } %18
}
declare i32 @llvm.eh.typeid.for.p0(ptr) #3
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
attributes #0 = { mustprogress noinline uwtable }
attributes #1 = { mustprogress noinline nounwind uwtable }
attributes #2 = { mustprogress noinline norecurse uwtable }
attributes #3 = { nounwind memory(none) }
attributes #4 = { nounwind }
attributes #5 = { noreturn }
!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"Homebrew clang version 23.1.3\"}
"

#guard result (runText cleanup "main") == "6"

/-- the thrown value's construction throws: Clang's pad calls `__cxa_free_exception`.

```cpp
int f() { throw 5; }
struct E { int v; E(int x) : v(x) {} };
int main() { try { throw E(f()); } catch (int x) { return x; } catch (E &e) { return 100; } }
```
Native: 5. -/
def freeExc : String := "
%struct.E = type { i32 }
$_ZN1EC2Ei = comdat any
$_ZTI1E = comdat any
$_ZTS1E = comdat any
@_ZTIi = external constant ptr
@_ZTI1E = linkonce_odr dso_local constant { ptr, ptr } { ptr getelementptr inbounds (ptr, ptr @_ZTVN10__cxxabiv117__class_type_infoE, i64 2), ptr @_ZTS1E }, comdat, align 8
@_ZTVN10__cxxabiv117__class_type_infoE = external global [0 x ptr]
@_ZTS1E = linkonce_odr dso_local constant [3 x i8] c\"1E\\00\", comdat, align 1
define dso_local noundef i32 @_Z1fv() #0 {
  %1 = call ptr @__cxa_allocate_exception(i64 4) #4
  store i32 5, ptr %1, align 16
  call void @__cxa_throw(ptr %1, ptr @_ZTIi, ptr null) #5
  unreachable
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
define dso_local noundef i32 @main() #1 personality ptr @__gxx_personality_v0 {
  %1 = call ptr @__cxa_allocate_exception(i64 4) #4
  %2 = invoke noundef i32 @_Z1fv()
          to label %3 unwind label %5
3:
  invoke void @_ZN1EC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %1, i32 noundef %2)
          to label %4 unwind label %5
4:
  invoke void @__cxa_throw(ptr %1, ptr @_ZTI1E, ptr null) #5
          to label %28 unwind label %9
5:
  %6 = landingpad { ptr, i32 }
          cleanup
          catch ptr @_ZTIi
          catch ptr @_ZTI1E
  %7 = extractvalue { ptr, i32 } %6, 0
  %8 = extractvalue { ptr, i32 } %6, 1
  call void @__cxa_free_exception(ptr %1) #4
  br label %13
9:
  %10 = landingpad { ptr, i32 }
          catch ptr @_ZTIi
          catch ptr @_ZTI1E
  %11 = extractvalue { ptr, i32 } %10, 0
  %12 = extractvalue { ptr, i32 } %10, 1
  br label %13
13:
  %.02 = phi i32 [ %12, %9 ], [ %8, %5 ]
  %.01 = phi ptr [ %11, %9 ], [ %7, %5 ]
  %14 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTIi) #4
  %15 = icmp eq i32 %.02, %14
  br i1 %15, label %16, label %19
16:
  %17 = call ptr @__cxa_begin_catch(ptr %.01) #4
  %18 = load i32, ptr %17, align 4
  call void @__cxa_end_catch() #4
  br label %24
19:
  %20 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTI1E) #4
  %21 = icmp eq i32 %.02, %20
  br i1 %21, label %22, label %25
22:
  %23 = call ptr @__cxa_begin_catch(ptr %.01) #4
  call void @__cxa_end_catch()
  br label %24
24:
  %.0 = phi i32 [ %18, %16 ], [ 100, %22 ]
  ret i32 %.0
25:
  %26 = insertvalue { ptr, i32 } poison, ptr %.01, 0
  %27 = insertvalue { ptr, i32 } %26, i32 %.02, 1
  resume { ptr, i32 } %27
28:
  unreachable
}
declare i32 @__gxx_personality_v0(...)
define linkonce_odr dso_local void @_ZN1EC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %0, i32 noundef %1) unnamed_addr #2 comdat align 2 {
  %3 = getelementptr inbounds nuw %struct.E, ptr %0, i32 0, i32 0
  store i32 %1, ptr %3, align 4
  ret void
}
declare void @__cxa_free_exception(ptr)
declare i32 @llvm.eh.typeid.for.p0(ptr) #3
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
attributes #0 = { mustprogress noinline uwtable }
attributes #1 = { mustprogress noinline norecurse uwtable }
attributes #2 = { mustprogress noinline nounwind uwtable }
attributes #3 = { nounwind memory(none) }
attributes #4 = { nounwind }
attributes #5 = { noreturn }
!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"Homebrew clang version 23.1.3\"}
"

#guard result (runText freeExc "main") == "5"

/-- a class without bases (`__class_type_info`) is caught only by its own handler.

```cpp
struct A { int a; }; struct B { int b; };
int main() { try { throw A{1}; } catch (const B &) { return 1; } catch (const A &x) { return 2 + x.a; } }
```
Native: 3. -/
def unrelated : String := "
%struct.A = type { i32 }
$_ZTI1B = comdat any
$_ZTS1B = comdat any
$_ZTI1A = comdat any
$_ZTS1A = comdat any
@_ZTI1B = linkonce_odr dso_local constant { ptr, ptr } { ptr getelementptr inbounds (ptr, ptr @_ZTVN10__cxxabiv117__class_type_infoE, i64 2), ptr @_ZTS1B }, comdat, align 8
@_ZTVN10__cxxabiv117__class_type_infoE = external global [0 x ptr]
@_ZTS1B = linkonce_odr dso_local constant [3 x i8] c\"1B\\00\", comdat, align 1
@_ZTI1A = linkonce_odr dso_local constant { ptr, ptr } { ptr getelementptr inbounds (ptr, ptr @_ZTVN10__cxxabiv117__class_type_infoE, i64 2), ptr @_ZTS1A }, comdat, align 8
@_ZTS1A = linkonce_odr dso_local constant [3 x i8] c\"1A\\00\", comdat, align 1
define dso_local noundef i32 @main() #0 personality ptr @__gxx_personality_v0 {
  %1 = call ptr @__cxa_allocate_exception(i64 4) #2
  %2 = getelementptr inbounds nuw %struct.A, ptr %1, i32 0, i32 0
  store i32 1, ptr %2, align 16
  invoke void @__cxa_throw(ptr %1, ptr @_ZTI1A, ptr null) #3
          to label %24 unwind label %3
3:
  %4 = landingpad { ptr, i32 }
          catch ptr @_ZTI1B
          catch ptr @_ZTI1A
  %5 = extractvalue { ptr, i32 } %4, 0
  %6 = extractvalue { ptr, i32 } %4, 1
  br label %7
7:
  %8 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTI1B) #2
  %9 = icmp eq i32 %6, %8
  br i1 %9, label %10, label %12
10:
  %11 = call ptr @__cxa_begin_catch(ptr %5) #2
  call void @__cxa_end_catch()
  br label %20
12:
  %13 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTI1A) #2
  %14 = icmp eq i32 %6, %13
  br i1 %14, label %15, label %21
15:
  %16 = call ptr @__cxa_begin_catch(ptr %5) #2
  %17 = getelementptr inbounds nuw %struct.A, ptr %16, i32 0, i32 0
  %18 = load i32, ptr %17, align 4
  %19 = add nsw i32 2, %18
  call void @__cxa_end_catch()
  br label %20
20:
  %.0 = phi i32 [ 1, %10 ], [ %19, %15 ]
  ret i32 %.0
21:
  %22 = insertvalue { ptr, i32 } poison, ptr %5, 0
  %23 = insertvalue { ptr, i32 } %22, i32 %6, 1
  resume { ptr, i32 } %23
24:
  unreachable
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
declare i32 @__gxx_personality_v0(...)
declare i32 @llvm.eh.typeid.for.p0(ptr) #1
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
attributes #0 = { mustprogress noinline norecurse uwtable }
attributes #1 = { nounwind memory(none) }
attributes #2 = { nounwind }
attributes #3 = { noreturn }
!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"Homebrew clang version 23.1.3\"}
"

#guard result (runText unrelated "main") == "3"

/-- an enumeration (`__enum_type_info`) is not caught by `catch (int)`.

```cpp
enum Color { Red, Green, Blue };
int main() { try { throw Blue; } catch (int) { return 1; } catch (Color c) { return 10 + c; } }
```
Native: 12. -/
def enumExc : String := "
$_ZTI5Color = comdat any
$_ZTS5Color = comdat any
@_ZTIi = external constant ptr
@_ZTI5Color = linkonce_odr dso_local constant { ptr, ptr } { ptr getelementptr inbounds (ptr, ptr @_ZTVN10__cxxabiv116__enum_type_infoE, i64 2), ptr @_ZTS5Color }, comdat, align 8
@_ZTVN10__cxxabiv116__enum_type_infoE = external global [0 x ptr]
@_ZTS5Color = linkonce_odr dso_local constant [7 x i8] c\"5Color\\00\", comdat, align 1
define dso_local noundef i32 @main() #0 personality ptr @__gxx_personality_v0 {
  %1 = call ptr @__cxa_allocate_exception(i64 4) #2
  store i32 2, ptr %1, align 16
  invoke void @__cxa_throw(ptr %1, ptr @_ZTI5Color, ptr null) #3
          to label %23 unwind label %2
2:
  %3 = landingpad { ptr, i32 }
          catch ptr @_ZTIi
          catch ptr @_ZTI5Color
  %4 = extractvalue { ptr, i32 } %3, 0
  %5 = extractvalue { ptr, i32 } %3, 1
  br label %6
6:
  %7 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTIi) #2
  %8 = icmp eq i32 %5, %7
  br i1 %8, label %9, label %12
9:
  %10 = call ptr @__cxa_begin_catch(ptr %4) #2
  %11 = load i32, ptr %10, align 4
  call void @__cxa_end_catch() #2
  br label %19
12:
  %13 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTI5Color) #2
  %14 = icmp eq i32 %5, %13
  br i1 %14, label %15, label %20
15:
  %16 = call ptr @__cxa_begin_catch(ptr %4) #2
  %17 = load i32, ptr %16, align 4
  %18 = add nsw i32 10, %17
  call void @__cxa_end_catch() #2
  br label %19
19:
  %.0 = phi i32 [ 1, %9 ], [ %18, %15 ]
  ret i32 %.0
20:
  %21 = insertvalue { ptr, i32 } poison, ptr %4, 0
  %22 = insertvalue { ptr, i32 } %21, i32 %5, 1
  resume { ptr, i32 } %22
23:
  unreachable
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
declare i32 @__gxx_personality_v0(...)
declare i32 @llvm.eh.typeid.for.p0(ptr) #1
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
attributes #0 = { mustprogress noinline norecurse uwtable }
attributes #1 = { nounwind memory(none) }
attributes #2 = { nounwind }
attributes #3 = { noreturn }
!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"Homebrew clang version 23.1.3\"}
"

#guard result (runText enumExc "main") == "12"

/-- a pointer handler binds the thrown pointer by value (`adjustedPtr`).

```cpp
int g = 7;
int main() { try { throw &g; } catch (int *p) { return *p; } }
```
Native: 7. -/
def ptrExc : String := "
@g = dso_local global i32 7, align 4
@_ZTIPi = external constant ptr
define dso_local noundef i32 @main() #0 personality ptr @__gxx_personality_v0 {
  %1 = call ptr @__cxa_allocate_exception(i64 8) #2
  store ptr @g, ptr %1, align 16
  invoke void @__cxa_throw(ptr %1, ptr @_ZTIPi, ptr null) #3
          to label %16 unwind label %2
2:
  %3 = landingpad { ptr, i32 }
          catch ptr @_ZTIPi
  %4 = extractvalue { ptr, i32 } %3, 0
  %5 = extractvalue { ptr, i32 } %3, 1
  br label %6
6:
  %7 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTIPi) #2
  %8 = icmp eq i32 %5, %7
  br i1 %8, label %9, label %13
9:
  %10 = call ptr @__cxa_begin_catch(ptr %4) #2
  %11 = load i32, ptr %10, align 4
  call void @__cxa_end_catch() #2
  br label %12
12:
  ret i32 %11
13:
  %14 = insertvalue { ptr, i32 } poison, ptr %4, 0
  %15 = insertvalue { ptr, i32 } %14, i32 %5, 1
  resume { ptr, i32 } %15
16:
  unreachable
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
declare i32 @__gxx_personality_v0(...)
declare i32 @llvm.eh.typeid.for.p0(ptr) #1
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
attributes #0 = { mustprogress noinline norecurse uwtable }
attributes #1 = { nounwind memory(none) }
attributes #2 = { nounwind }
attributes #3 = { noreturn }
!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"Homebrew clang version 23.1.3\"}
"

#guard result (runText ptrExc "main") == "7"

/-- `corpus/stage2/src/cxx_exceptions.cpp` at -O0 (`gen.sh`); -O1 and -O2 also give 12.

```cpp
// throw / catch: needs __cxa_allocate_exception, __cxa_throw and invoke/landingpad, which llubi
// does not implement (no unwinding). Expected oracle gap at every level.
#include "rt.h"
struct Err { int code; };
static int parse_digit(char c) { if (c < '0' || c > '9') throw Err{ c }; return c - '0'; }
int main() {
  const char *s = "12x4"; int acc = 0;
  for (int i = 0; s[i]; ++i) { try { acc = acc * 10 + parse_digit(s[i]); } catch (const Err &e) { printf("bad %d\n", e.code); acc += 1000; } }
  printf("%d\n", acc);
  return acc & 0x7f;
}
```
Native: 12 (prints `bad 120`, `10124`). -/
def corpusO0 : String := "
%struct.Err = type { i32 }
$__clang_call_terminate = comdat any
$_ZTI3Err = comdat any
$_ZTS3Err = comdat any
@.str = private unnamed_addr constant [5 x i8] c\"12x4\\00\", align 1
@_ZTI3Err = linkonce_odr dso_local constant { ptr, ptr } { ptr getelementptr inbounds (ptr, ptr @_ZTVN10__cxxabiv117__class_type_infoE, i64 2), ptr @_ZTS3Err }, comdat, align 8
@_ZTVN10__cxxabiv117__class_type_infoE = external global [0 x ptr]
@_ZTS3Err = linkonce_odr dso_local constant [5 x i8] c\"3Err\\00\", comdat, align 1
@.str.1 = private unnamed_addr constant [8 x i8] c\"bad %d\\0A\\00\", align 1
@.str.2 = private unnamed_addr constant [4 x i8] c\"%d\\0A\\00\", align 1
define dso_local noundef i32 @main() #0 personality ptr @__gxx_personality_v0 {
entry:
  br label %for.cond
for.cond:
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %acc.0 = phi i32 [ 0, %entry ], [ %acc.1, %for.inc ]
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds i8, ptr @.str, i64 %idxprom
  %0 = load i8, ptr %arrayidx, align 1
  %tobool = icmp ne i8 %0, 0
  br i1 %tobool, label %for.body, label %for.end
for.body:
  %mul = mul nsw i32 %acc.0, 10
  %idxprom1 = sext i32 %i.0 to i64
  %arrayidx2 = getelementptr inbounds i8, ptr @.str, i64 %idxprom1
  %1 = load i8, ptr %arrayidx2, align 1
  %call = invoke noundef i32 @_ZL11parse_digitc(i8 noundef signext %1)
          to label %invoke.cont unwind label %lpad
invoke.cont:
  %add = add nsw i32 %mul, %call
  br label %try.cont
lpad:
  %2 = landingpad { ptr, i32 }
          catch ptr @_ZTI3Err
  %3 = extractvalue { ptr, i32 } %2, 0
  %4 = extractvalue { ptr, i32 } %2, 1
  br label %catch.dispatch
catch.dispatch:
  %5 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTI3Err) #5
  %matches = icmp eq i32 %4, %5
  br i1 %matches, label %catch, label %eh.resume
catch:
  %6 = call ptr @__cxa_begin_catch(ptr %3) #5
  %code = getelementptr inbounds nuw %struct.Err, ptr %6, i32 0, i32 0
  %7 = load i32, ptr %code, align 4
  %call5 = invoke i32 (ptr, ...) @printf(ptr noundef @.str.1, i32 noundef %7)
          to label %invoke.cont4 unwind label %lpad3
invoke.cont4:
  %add6 = add nsw i32 %acc.0, 1000
  call void @__cxa_end_catch()
  br label %try.cont
try.cont:
  %acc.1 = phi i32 [ %add, %invoke.cont ], [ %add6, %invoke.cont4 ]
  br label %for.inc
for.inc:
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5
lpad3:
  %8 = landingpad { ptr, i32 }
          cleanup
  %9 = extractvalue { ptr, i32 } %8, 0
  %10 = extractvalue { ptr, i32 } %8, 1
  invoke void @__cxa_end_catch()
          to label %invoke.cont7 unwind label %terminate.lpad
invoke.cont7:
  br label %eh.resume
for.end:
  %call8 = call i32 (ptr, ...) @printf(ptr noundef @.str.2, i32 noundef %acc.0)
  %and = and i32 %acc.0, 127
  ret i32 %and
eh.resume:
  %exn.slot.0 = phi ptr [ %9, %invoke.cont7 ], [ %3, %catch.dispatch ]
  %ehselector.slot.0 = phi i32 [ %10, %invoke.cont7 ], [ %4, %catch.dispatch ]
  %lpad.val = insertvalue { ptr, i32 } poison, ptr %exn.slot.0, 0
  %lpad.val11 = insertvalue { ptr, i32 } %lpad.val, i32 %ehselector.slot.0, 1
  resume { ptr, i32 } %lpad.val11
terminate.lpad:
  %11 = landingpad { ptr, i32 }
          catch ptr null
  %12 = extractvalue { ptr, i32 } %11, 0
  call void @__clang_call_terminate(ptr %12) #6
  unreachable
}
define internal noundef i32 @_ZL11parse_digitc(i8 noundef signext %c) #1 {
entry:
  %conv = sext i8 %c to i32
  %cmp = icmp slt i32 %conv, 48
  br i1 %cmp, label %if.then, label %lor.lhs.false
lor.lhs.false:
  %conv1 = sext i8 %c to i32
  %cmp2 = icmp sgt i32 %conv1, 57
  br i1 %cmp2, label %if.then, label %if.end
if.then:
  %exception = call ptr @__cxa_allocate_exception(i64 4) #5
  %code = getelementptr inbounds nuw %struct.Err, ptr %exception, i32 0, i32 0
  %conv3 = sext i8 %c to i32
  store i32 %conv3, ptr %code, align 16
  call void @__cxa_throw(ptr %exception, ptr @_ZTI3Err, ptr null) #7
  unreachable
if.end:
  %conv4 = sext i8 %c to i32
  %sub = sub nsw i32 %conv4, 48
  ret i32 %sub
}
declare i32 @__gxx_personality_v0(...)
declare i32 @llvm.eh.typeid.for.p0(ptr) #2
declare ptr @__cxa_begin_catch(ptr)
declare i32 @printf(ptr noundef, ...) #3
declare void @__cxa_end_catch()
define linkonce_odr hidden void @__clang_call_terminate(ptr noundef %0) #4 comdat {
  %2 = call ptr @__cxa_begin_catch(ptr %0) #5
  call void @_ZSt9terminatev() #6
  unreachable
}
declare void @_ZSt9terminatev()
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
attributes #0 = { mustprogress noinline norecurse uwtable }
attributes #1 = { mustprogress noinline uwtable }
attributes #2 = { nounwind memory(none) }
attributes #3 = { \"frame-pointer\"=\"all\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #4 = { noinline noreturn nounwind uwtable }
attributes #5 = { nounwind }
attributes #6 = { noreturn nounwind }
attributes #7 = { noreturn }
!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"Homebrew clang version 23.1.3\"}
!5 = distinct !{!5, !6}
!6 = !{!\"llvm.loop.mustprogress\"}
"

#guard result (runText corpusO0 "main") == "12"

/-- an exception unwinding out of `main` is `trap`.

```cpp
int main() { throw 1; }
```
Native: abort (134). -/
def uncaught : String := "
@_ZTIi = external constant ptr
define dso_local noundef i32 @main() #0 {
  %1 = call ptr @__cxa_allocate_exception(i64 4) #1
  store i32 1, ptr %1, align 16
  call void @__cxa_throw(ptr %1, ptr @_ZTIi, ptr null) #2
  unreachable
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
attributes #0 = { mustprogress noinline norecurse uwtable }
attributes #1 = { nounwind }
attributes #2 = { noreturn }
!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"Homebrew clang version 23.1.3\"}
"

#guard ends uncaught (· matches .trap)

/-- uncaught through a cleanup: `trap`. The real runtime's search phase finds no handler and calls `std::terminate` without running `~D`; this semantics runs the cleanup first (a known divergence, same outcome; docs: calls, "Uncaught exceptions: cleanups, then trap").

```cpp
int counter = 0;
struct D { ~D() { counter += 5; } };
void g() { throw 1; }
int main() { D d; g(); return counter; }
```
Native: abort (134), `~D` not run. -/
def uncaughtCleanup : String := "
%struct.D = type { i8 }
$_ZN1DD2Ev = comdat any
@counter = dso_local global i32 0, align 4
@_ZTIi = external constant ptr
define dso_local void @_Z1gv() #0 {
  %1 = call ptr @__cxa_allocate_exception(i64 4) #3
  store i32 1, ptr %1, align 16
  call void @__cxa_throw(ptr %1, ptr @_ZTIi, ptr null) #4
  unreachable
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
define dso_local noundef i32 @main() #1 personality ptr @__gxx_personality_v0 {
  %1 = alloca %struct.D, align 1
  invoke void @_Z1gv()
          to label %2 unwind label %4
2:
  %3 = load i32, ptr @counter, align 4
  call void @_ZN1DD2Ev(ptr noundef nonnull align 1 dereferenceable(1) %1) #3
  ret i32 %3
4:
  %5 = landingpad { ptr, i32 }
          cleanup
  %6 = extractvalue { ptr, i32 } %5, 0
  %7 = extractvalue { ptr, i32 } %5, 1
  call void @_ZN1DD2Ev(ptr noundef nonnull align 1 dereferenceable(1) %1) #3
  br label %8
8:
  %9 = insertvalue { ptr, i32 } poison, ptr %6, 0
  %10 = insertvalue { ptr, i32 } %9, i32 %7, 1
  resume { ptr, i32 } %10
}
declare i32 @__gxx_personality_v0(...)
define linkonce_odr dso_local void @_ZN1DD2Ev(ptr noundef nonnull align 1 dereferenceable(1) %0) unnamed_addr #2 comdat align 2 {
  %2 = load i32, ptr @counter, align 4
  %3 = add nsw i32 %2, 5
  store i32 %3, ptr @counter, align 4
  ret void
}
attributes #0 = { mustprogress noinline uwtable }
attributes #1 = { mustprogress noinline norecurse uwtable }
attributes #2 = { mustprogress noinline nounwind uwtable }
attributes #3 = { nounwind }
attributes #4 = { noreturn }
!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"Homebrew clang version 23.1.3\"}
"

#guard ends uncaughtCleanup (· matches .trap)

/-- the caught `int` is freed by `__cxa_end_catch`: reading it afterwards is UB.

```cpp
int main() { int *p = 0; try { throw 9; } catch (int &x) { p = &x; } return *p; }
```
Native: 0 (reads freed memory). -/
def useAfter : String := "
@_ZTIi = external constant ptr
define dso_local noundef i32 @main() #0 personality ptr @__gxx_personality_v0 {
  %1 = call ptr @__cxa_allocate_exception(i64 4) #2
  store i32 9, ptr %1, align 16
  invoke void @__cxa_throw(ptr %1, ptr @_ZTIi, ptr null) #3
          to label %16 unwind label %2
2:
  %3 = landingpad { ptr, i32 }
          catch ptr @_ZTIi
  %4 = extractvalue { ptr, i32 } %3, 0
  %5 = extractvalue { ptr, i32 } %3, 1
  br label %6
6:
  %7 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTIi) #2
  %8 = icmp eq i32 %5, %7
  br i1 %8, label %9, label %13
9:
  %10 = call ptr @__cxa_begin_catch(ptr %4) #2
  call void @__cxa_end_catch() #2
  br label %11
11:
  %12 = load i32, ptr %10, align 4
  ret i32 %12
13:
  %14 = insertvalue { ptr, i32 } poison, ptr %4, 0
  %15 = insertvalue { ptr, i32 } %14, i32 %5, 1
  resume { ptr, i32 } %15
16:
  unreachable
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
declare i32 @__gxx_personality_v0(...)
declare i32 @llvm.eh.typeid.for.p0(ptr) #1
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
attributes #0 = { mustprogress noinline norecurse uwtable }
attributes #1 = { nounwind memory(none) }
attributes #2 = { nounwind }
attributes #3 = { noreturn }
!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"Homebrew clang version 23.1.3\"}
"

#guard ends useAfter (· matches .ub _)

/-- derived-to-base needs the class hierarchy (`__si_class_type_info`): `unsupported`, never a wrong match.

```cpp
struct B { int b; }; struct D : B { int d; };
int main() { try { throw D{{1}, 2}; } catch (const B &x) { return x.b; } }
```
Native: 1. -/
def derived : String := "
%struct.B = type { i32 }
%struct.D = type { %struct.B, i32 }
$_ZTI1B = comdat any
$_ZTS1B = comdat any
$_ZTI1D = comdat any
$_ZTS1D = comdat any
@_ZTI1B = linkonce_odr dso_local constant { ptr, ptr } { ptr getelementptr inbounds (ptr, ptr @_ZTVN10__cxxabiv117__class_type_infoE, i64 2), ptr @_ZTS1B }, comdat, align 8
@_ZTVN10__cxxabiv117__class_type_infoE = external global [0 x ptr]
@_ZTS1B = linkonce_odr dso_local constant [3 x i8] c\"1B\\00\", comdat, align 1
@_ZTI1D = linkonce_odr dso_local constant { ptr, ptr, ptr } { ptr getelementptr inbounds (ptr, ptr @_ZTVN10__cxxabiv120__si_class_type_infoE, i64 2), ptr @_ZTS1D, ptr @_ZTI1B }, comdat, align 8
@_ZTVN10__cxxabiv120__si_class_type_infoE = external global [0 x ptr]
@_ZTS1D = linkonce_odr dso_local constant [3 x i8] c\"1D\\00\", comdat, align 1
define dso_local noundef i32 @main() #0 personality ptr @__gxx_personality_v0 {
  %1 = call ptr @__cxa_allocate_exception(i64 8) #2
  %2 = getelementptr inbounds nuw %struct.B, ptr %1, i32 0, i32 0
  store i32 1, ptr %2, align 16
  %3 = getelementptr inbounds nuw %struct.D, ptr %1, i32 0, i32 1
  store i32 2, ptr %3, align 4
  invoke void @__cxa_throw(ptr %1, ptr @_ZTI1D, ptr null) #3
          to label %19 unwind label %4
4:
  %5 = landingpad { ptr, i32 }
          catch ptr @_ZTI1B
  %6 = extractvalue { ptr, i32 } %5, 0
  %7 = extractvalue { ptr, i32 } %5, 1
  br label %8
8:
  %9 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTI1B) #2
  %10 = icmp eq i32 %7, %9
  br i1 %10, label %11, label %16
11:
  %12 = call ptr @__cxa_begin_catch(ptr %6) #2
  %13 = getelementptr inbounds nuw %struct.B, ptr %12, i32 0, i32 0
  %14 = load i32, ptr %13, align 4
  call void @__cxa_end_catch()
  br label %15
15:
  ret i32 %14
16:
  %17 = insertvalue { ptr, i32 } poison, ptr %6, 0
  %18 = insertvalue { ptr, i32 } %17, i32 %7, 1
  resume { ptr, i32 } %18
19:
  unreachable
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
declare i32 @__gxx_personality_v0(...)
declare i32 @llvm.eh.typeid.for.p0(ptr) #1
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
attributes #0 = { mustprogress noinline norecurse uwtable }
attributes #1 = { nounwind memory(none) }
attributes #2 = { nounwind }
attributes #3 = { noreturn }
!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"Homebrew clang version 23.1.3\"}
"

#guard ends derived (· matches .unsupported _)

/-- a qualification conversion `int*` to `const int*`: `unsupported`.

```cpp
int g = 7;
int main() { try { throw &g; } catch (const int *p) { return *p; } }
```
Native: 7. -/
def ptrConv : String := "
@g = dso_local global i32 7, align 4
@_ZTIPKi = external constant ptr
@_ZTIPi = external constant ptr
define dso_local noundef i32 @main() #0 personality ptr @__gxx_personality_v0 {
  %1 = call ptr @__cxa_allocate_exception(i64 8) #2
  store ptr @g, ptr %1, align 16
  invoke void @__cxa_throw(ptr %1, ptr @_ZTIPi, ptr null) #3
          to label %16 unwind label %2
2:
  %3 = landingpad { ptr, i32 }
          catch ptr @_ZTIPKi
  %4 = extractvalue { ptr, i32 } %3, 0
  %5 = extractvalue { ptr, i32 } %3, 1
  br label %6
6:
  %7 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTIPKi) #2
  %8 = icmp eq i32 %5, %7
  br i1 %8, label %9, label %13
9:
  %10 = call ptr @__cxa_begin_catch(ptr %4) #2
  %11 = load i32, ptr %10, align 4
  call void @__cxa_end_catch() #2
  br label %12
12:
  ret i32 %11
13:
  %14 = insertvalue { ptr, i32 } poison, ptr %4, 0
  %15 = insertvalue { ptr, i32 } %14, i32 %5, 1
  resume { ptr, i32 } %15
16:
  unreachable
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
declare i32 @__gxx_personality_v0(...)
declare i32 @llvm.eh.typeid.for.p0(ptr) #1
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
attributes #0 = { mustprogress noinline norecurse uwtable }
attributes #1 = { nounwind memory(none) }
attributes #2 = { nounwind }
attributes #3 = { noreturn }
!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"Homebrew clang version 23.1.3\"}
"

#guard ends ptrConv (· matches .unsupported _)

/-- `__cxa_end_catch` of an exception with a non-trivial destructor: `unsupported`.

```cpp
int n = 0;
struct E { int v; ~E() { n++; } };
int main() { try { throw E{4}; } catch (const E &e) { return e.v; } }
```
Native: 4. -/
def dtorExc : String := "
%struct.E = type { i32 }
$_ZN1ED2Ev = comdat any
$_ZTI1E = comdat any
$_ZTS1E = comdat any
@n = dso_local global i32 0, align 4
@_ZTI1E = linkonce_odr dso_local constant { ptr, ptr } { ptr getelementptr inbounds (ptr, ptr @_ZTVN10__cxxabiv117__class_type_infoE, i64 2), ptr @_ZTS1E }, comdat, align 8
@_ZTVN10__cxxabiv117__class_type_infoE = external global [0 x ptr]
@_ZTS1E = linkonce_odr dso_local constant [3 x i8] c\"1E\\00\", comdat, align 1
define dso_local noundef i32 @main() #0 personality ptr @__gxx_personality_v0 {
  %1 = call ptr @__cxa_allocate_exception(i64 4) #3
  %2 = getelementptr inbounds nuw %struct.E, ptr %1, i32 0, i32 0
  store i32 4, ptr %2, align 16
  invoke void @__cxa_throw(ptr %1, ptr @_ZTI1E, ptr @_ZN1ED2Ev) #4
          to label %18 unwind label %3
3:
  %4 = landingpad { ptr, i32 }
          catch ptr @_ZTI1E
  %5 = extractvalue { ptr, i32 } %4, 0
  %6 = extractvalue { ptr, i32 } %4, 1
  br label %7
7:
  %8 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTI1E) #3
  %9 = icmp eq i32 %6, %8
  br i1 %9, label %10, label %15
10:
  %11 = call ptr @__cxa_begin_catch(ptr %5) #3
  %12 = getelementptr inbounds nuw %struct.E, ptr %11, i32 0, i32 0
  %13 = load i32, ptr %12, align 4
  call void @__cxa_end_catch()
  br label %14
14:
  ret i32 %13
15:
  %16 = insertvalue { ptr, i32 } poison, ptr %5, 0
  %17 = insertvalue { ptr, i32 } %16, i32 %6, 1
  resume { ptr, i32 } %17
18:
  unreachable
}
declare ptr @__cxa_allocate_exception(i64)
define linkonce_odr dso_local void @_ZN1ED2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %0) unnamed_addr #1 comdat align 2 {
  %2 = load i32, ptr @n, align 4
  %3 = add nsw i32 %2, 1
  store i32 %3, ptr @n, align 4
  ret void
}
declare void @__cxa_throw(ptr, ptr, ptr)
declare i32 @__gxx_personality_v0(...)
declare i32 @llvm.eh.typeid.for.p0(ptr) #2
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
attributes #0 = { mustprogress noinline norecurse uwtable }
attributes #1 = { mustprogress noinline nounwind uwtable }
attributes #2 = { nounwind memory(none) }
attributes #3 = { nounwind }
attributes #4 = { noreturn }
!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"Homebrew clang version 23.1.3\"}
"

#guard ends dtorExc (· matches .unsupported _)

/-- `throw;` (`__cxa_rethrow`): `unsupported`.

```cpp
int main() { try { try { throw 1; } catch (...) { throw; } } catch (int x) { return x; } }
```
Native: 1. -/
def rethrow : String := "
$__clang_call_terminate = comdat any
@_ZTIi = external constant ptr
define dso_local noundef i32 @main() #0 personality ptr @__gxx_personality_v0 {
  %1 = call ptr @__cxa_allocate_exception(i64 4) #3
  store i32 1, ptr %1, align 16
  invoke void @__cxa_throw(ptr %1, ptr @_ZTIi, ptr null) #4
          to label %27 unwind label %2
2:
  %3 = landingpad { ptr, i32 }
          catch ptr null
  %4 = extractvalue { ptr, i32 } %3, 0
  %5 = extractvalue { ptr, i32 } %3, 1
  br label %6
6:
  %7 = call ptr @__cxa_begin_catch(ptr %4) #3
  invoke void @__cxa_rethrow() #4
          to label %27 unwind label %8
8:
  %9 = landingpad { ptr, i32 }
          cleanup
          catch ptr @_ZTIi
  %10 = extractvalue { ptr, i32 } %9, 0
  %11 = extractvalue { ptr, i32 } %9, 1
  invoke void @__cxa_end_catch()
          to label %12 unwind label %24
12:
  br label %13
13:
  %14 = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTIi) #3
  %15 = icmp eq i32 %11, %14
  br i1 %15, label %16, label %21
16:
  %17 = call ptr @__cxa_begin_catch(ptr %10) #3
  %18 = load i32, ptr %17, align 4
  call void @__cxa_end_catch() #3
  br label %20
19:
  br label %20
20:
  ret i32 %18
21:
  %22 = insertvalue { ptr, i32 } poison, ptr %10, 0
  %23 = insertvalue { ptr, i32 } %22, i32 %11, 1
  resume { ptr, i32 } %23
24:
  %25 = landingpad { ptr, i32 }
          catch ptr null
  %26 = extractvalue { ptr, i32 } %25, 0
  call void @__clang_call_terminate(ptr %26) #5
  unreachable
27:
  unreachable
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
declare i32 @__gxx_personality_v0(...)
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_rethrow()
declare void @__cxa_end_catch()
define linkonce_odr hidden void @__clang_call_terminate(ptr noundef %0) #1 comdat {
  %2 = call ptr @__cxa_begin_catch(ptr %0) #3
  call void @_ZSt9terminatev() #5
  unreachable
}
declare void @_ZSt9terminatev()
declare i32 @llvm.eh.typeid.for.p0(ptr) #2
attributes #0 = { mustprogress noinline norecurse uwtable }
attributes #1 = { noinline noreturn nounwind uwtable }
attributes #2 = { nounwind memory(none) }
attributes #3 = { nounwind }
attributes #4 = { noreturn }
attributes #5 = { noreturn nounwind }
!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"Homebrew clang version 23.1.3\"}
"

#guard ends rethrow (· matches .unsupported _)

/-! ## Exception objects are the runtime's: their own allocation family -/

-- `operator delete` of an exception's block: the Itanium C++ ABI does not say how
-- `__cxa_allocate_exception` allocates, so whether `operator delete` may free it is left open:
-- `unsupported` (`Libc.cxxUnsettled`).
#guard ((result (runText "
declare ptr @__cxa_allocate_exception(i64)
declare void @_ZdlPv(ptr)
define i32 @main() {
  %e = call ptr @__cxa_allocate_exception(i64 4)
  %b = getelementptr i8, ptr %e, i64 -32
  call void @_ZdlPv(ptr %b)
  ret i32 0
}" "main")).splitOn "unsupported").length > 1

-- Throwing an `operator new` block with a forged header: not an exception object (`d2.ll`).
#guard result (runText "
@_ZTIi = external constant ptr
declare ptr @_Znwm(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
declare i32 @__gxx_personality_v0(...)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
define i32 @main() personality ptr @__gxx_personality_v0 {
  %b = call ptr @_Znwm(i64 64)
  call void @llvm.memset.p0.i64(ptr %b, i8 0, i64 64, i1 false)
  store ptr null, ptr %b
  %b8 = getelementptr i8, ptr %b, i64 8
  store ptr null, ptr %b8
  %b16 = getelementptr i8, ptr %b, i64 16
  %o = getelementptr i8, ptr %b, i64 32
  store ptr %o, ptr %b16
  invoke void @__cxa_throw(ptr %o, ptr @_ZTIi, ptr null) to label %n unwind label %lp
n:
  ret i32 1
lp:
  %x = landingpad { ptr, i32 } catch ptr null
  %ex = extractvalue { ptr, i32 } %x, 0
  %c = call ptr @__cxa_begin_catch(ptr %ex)
  call void @__cxa_end_catch()
  ret i32 7
}" "main") == "ub"

/-! ## `resume` needs an in-flight exception, wherever the unwinding ends -/

/-- `resume` of `payload` out of `@f`, through `main` (`j2.ll`). -/
def resumeOut (payload : String) : String := s!"
declare i32 @__gxx_personality_v0(...)
define void @f() personality ptr @__gxx_personality_v0 \{
  resume \{ ptr, i32 } {payload}
}
define i32 @main() \{
  call void @f()
  ret i32 0
}"

#guard result (runText (resumeOut "zeroinitializer") "main") == "ub"
#guard result (runText (resumeOut "poison") "main") == "ub"

/-! ## The runtime's effects and `nosync` (the Itanium C++ ABI's functions as named target facts)

`Eh.Fn.effects` gives each runtime function the location kinds it accesses, judged as a
built-in's: a write its own `memory(...)` or a live activation's excludes is UB, a read either
excludes is `unsupported` after the call's decided UB (`Libc.runtimePending`); and a runtime
function that may synchronise (`Eh.Fn.maySync`) called under `nosync` in a module that may run
another thread is `unsupported` there too. -/

/-- `@w`, with function attributes `wAttrs`, allocates an exception object and frees it;
`main` calls `@w`. `{decls}` are added declarations (an environment frame makes the module one that
may run another thread, `Module.mayRunThreads`), `{allocAttrs}` the allocation's declaration's
function attributes. -/
def rtSrc (wAttrs : String) (decls : String := "") (allocAttrs : String := "")
    (freed : String := "%p") : String := s!"
declare ptr @__cxa_allocate_exception(i64) {allocAttrs}
declare void @__cxa_free_exception(ptr)
{decls}
define void @w() {wAttrs} \{
  %p = call ptr @__cxa_allocate_exception(i64 4)
  call void @__cxa_free_exception(ptr {freed})
  ret void
}
define i32 @main() \{
  call void @w()
  ret i32 7
}"

#guard result (runText (rtSrc "") "main") == "7"
-- The allocator is inaccessible memory: under `memory(none)`, or `memory(inaccessiblemem: read)`,
-- the runtime's write is UB (LangRef c46feed:2334-2335); under `write`, its read is
-- `unsupported` (poison in LangRef); `readwrite` lets it run.
#guard result (runText (rtSrc "memory(none)") "main") == "ub"
#guard result (runText (rtSrc "memory(inaccessiblemem: read)") "main") == "ub"
#guard ends (rtSrc "memory(inaccessiblemem: write)") (· matches .unsupported _)
#guard result (runText (rtSrc "memory(inaccessiblemem: readwrite)") "main") == "7"
-- The declaration's own `memory(...)` is a claim about the runtime function: excluding its writes
-- is UB.
#guard result (runText (rtSrc "" (allocAttrs := "memory(argmem: readwrite)")) "main") == "ub"
-- `nosync` in a module that may run another thread (an environment frame is declared): whether
-- the allocator synchronises with that thread is not modelled, `unsupported`; in a module that runs
-- one thread, defined.
#guard ends (rtSrc "nosync" "declare void @user_ext_fn()") (· matches .unsupported _)
#guard result (runText (rtSrc "nosync") "main") == "7"
-- The call's decided UB first: freeing what is not an exception object, in the same call whose
-- `unsupported` answer would come after it.
def rtFreeNull (wAttrs : String) (decls : String := "") : String :=
  (rtSrc wAttrs decls (freed := "null")).replace
    "  %p = call ptr @__cxa_allocate_exception(i64 4)\n" ""
#guard result (runText (rtFreeNull "nosync" "declare void @user_ext_fn()") "main") == "ub"
#guard result (runText (rtFreeNull "memory(inaccessiblemem: write)") "main") == "ub"

end LLVM2Lean.Tests.IR.Sem.Eh
