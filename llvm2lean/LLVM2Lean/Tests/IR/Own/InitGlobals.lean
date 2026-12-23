import LLVM2Lean.IR.Own.Globals
import LLVM2Lean.Frontend.LLDef

/-!
# Tests for `LLVM2Lean.IR.Own.InitGlobals` and the bridges of `LLVM2Lean.IR.Own.Globals`

`globalsInitOK`, `init_globals_of_wf` (with `m.wf` by `decide +kernel`, `Module.check_iff`) and the
bridges `InitGlobals.ownArr`, `InitGlobals.ownSlotI`, `InitGlobals.accessOK_read`,
`InitGlobals.accessOK_write`, `own_sep_globalArr`, on:

1. a module whose `assert(0)` emits three string globals, one of 84 bytes;
2. a constant aggregate global that `llvm.memcpy` copies into a stack slot;
3. a mutable `i32` global;
4. globals initialised with the address of another global and of a function;
5. a constant `getelementptr` initialiser, outside the static fragment: `globalsInitOK` is `false`.

The modules of 1 and 2 are Clang's `-O0` IR of two programs of sv-benchmarks, cut down to what the
tests need, with a placeholder of the same length as the assertion's file name
(`THIRD-PARTY.md`, "Code from other projects").
-/

open Std.WP Lean.Order

namespace LLVM2Lean.Tests.IR.Own.InitGlobals

open LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp MemModel

/-- The run's main thread, which `IR.run` supplies. -/
local instance : Who := Who.main

/-! ## 1. Three string globals -/

ll_def strGlobalsMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

@.str = private unnamed_addr constant [2 x i8] c\"0\\00\", align 1
@.str.1 = private unnamed_addr constant [84 x i8] c\"sv-benchmarks/c/firmware-common-simple/enum_int_cast_with_a_long_path_for_test.c\\00\\00\\00\\00\", align 1
@__PRETTY_FUNCTION__.reach_error = private unnamed_addr constant [19 x i8] c\"void reach_error()\\00\", align 1

define dso_local void @reach_error() {
  call void @__assert_fail(ptr noundef @.str, ptr noundef @.str.1, i32 noundef 10, ptr noundef @__PRETTY_FUNCTION__.reach_error)
  unreachable
}

declare void @__assert_fail(ptr noundef, ptr noundef, i32 noundef, ptr noundef)

define dso_local i64 @foo() {
  ret i64 -9223372036854775808
}

define dso_local i32 @main() {
  %1 = call i64 @foo()
  %2 = icmp eq i64 %1, -9223372036854775808
  br i1 %2, label %4, label %3

3:
  call void @reach_error()
  ret i32 1

4:
  ret i32 0
}
"


#guard globalsInitOK strGlobalsMod == true
#guard maxGlobalSize strGlobalsMod == 84

theorem strGlobals_init :
    TST (· = St.init) (IR.initModule strGlobalsMod) (fun _ s => InitGlobals strGlobalsMod s) :=
  init_globals_of_wf ((Module.check_iff _).mp (by decide +kernel)) (by decide +kernel)

/-! ## 2. A constant aggregate global and `llvm.memcpy` -/

ll_def memcpyGlobalMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

%union.u = type { i64 }

@.str = private unnamed_addr constant [2 x i8] c\"0\\00\", align 1
@__const.main.x = private unnamed_addr constant { [2 x i32] } { [2 x i32] [i32 1, i32 1] }, align 8

define dso_local void @reach_error() {
  call void @__assert_fail(ptr noundef @.str, ptr noundef @.str, i32 noundef 1, ptr noundef @.str)
  unreachable
}

declare void @__assert_fail(ptr noundef, ptr noundef, i32 noundef, ptr noundef)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg)

define dso_local i32 @main() {
  %1 = alloca %union.u, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %1, ptr align 8 @__const.main.x, i64 8, i1 false)
  %2 = load i64, ptr %1, align 8
  %3 = icmp ne i64 %2, 4294967297
  br i1 %3, label %4, label %5

4:
  call void @reach_error()
  ret i32 1

5:
  ret i32 0
}
"

def constXBytes : List Byte :=
  [Byte.ofBits 1, Byte.ofBits 0, Byte.ofBits 0, Byte.ofBits 0,
   Byte.ofBits 1, Byte.ofBits 0, Byte.ofBits 0, Byte.ofBits 0]

#guard globalsInitOK memcpyGlobalMod == true
#guard globalInitBytes memcpyGlobalMod memcpyGlobalMod.globals[1]! == some constXBytes


theorem memcpyGlobal_init :
    TST (· = St.init) (IR.initModule memcpyGlobalMod) (fun _ s => InitGlobals memcpyGlobalMod s) :=
  init_globals_of_wf ((Module.check_iff _).mp (by decide +kernel)) (by decide)

theorem memcpyGlobal_own_x {s : St} (h : InitGlobals memcpyGlobalMod s) :
    own (LLVM2Lean.IR.Own.ownArr (globalPtr 1) Perm.full constXBytes) s.mem :=
  h.ownArr 1 (Nat.lt_succ_self 1) rfl

theorem memcpyGlobal_accessOK_x {s : St} (h : InitGlobals memcpyGlobalMod s) :
    AccessOK (globOf s.mem) (globalPtr 1) 8 1 .read :=
  h.accessOK_read 1 (Nat.lt_succ_self 1) (Nat.le_refl 8) ⟨Nat.zero_lt_succ 7, Nat.mod_one _⟩

theorem memcpyGlobal_sep {s : St} (h : InitGlobals memcpyGlobalMod s) :
    own (LLVM2Lean.IR.Own.ownArr (globalPtr 0) Perm.full [Byte.ofBits 48, Byte.ofBits 0] ∗
      LLVM2Lean.IR.Own.ownArr (globalPtr 1) Perm.full constXBytes) s.mem :=
  own_sep_globalArr Nat.zero_ne_one
    (h.ownArr 0 (Nat.zero_lt_succ 1) rfl)
    (memcpyGlobal_own_x h)

/-! ## 3. A mutable `i32` global -/

ll_def mutGlobalMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

@x = dso_local global i32 0, align 4

define dso_local i32 @main() {
  %1 = load i32, ptr @x, align 4
  %2 = add nsw i32 %1, 1
  ret i32 %2
}
"

#guard globalsInitOK mutGlobalMod == true

theorem mutGlobal_init :
    TST (· = St.init) (IR.initModule mutGlobalMod) (fun _ s => InitGlobals mutGlobalMod s) :=
  init_globals_of_wf ((Module.check_iff _).mp (by decide +kernel)) (by decide)

theorem mutGlobal_ownSlotI {s : St} (h : InitGlobals mutGlobalMod s) :
    own (slotI 32 (globalPtr 0) 0#32) s.mem :=
  h.ownSlotI 0 (Nat.zero_lt_succ 0) rfl

theorem mutGlobal_accessOK_write {s : St} (h : InitGlobals mutGlobalMod s) :
    AccessOK (globOf s.mem) (globalPtr 0) 4 4 .write :=
  h.accessOK_write 0 (Nat.zero_lt_succ 0) rfl (Nat.le_refl 4) ⟨Nat.zero_lt_succ 3, Nat.mod_self 4⟩

/-! ## 4. Globals initialised with addresses -/

ll_def ptrGlobalMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

@x = dso_local global i32 15, align 4
@px = dso_local global ptr @x, align 8
@pf = dso_local global ptr @main, align 8

define dso_local i32 @main() {
  ret i32 0
}
"

#guard globalsInitOK ptrGlobalMod == true

theorem ptrGlobal_init :
    TST (· = St.init) (IR.initModule ptrGlobalMod) (fun _ s => InitGlobals ptrGlobalMod s) :=
  init_globals_of_wf ((Module.check_iff _).mp (by decide +kernel)) (by decide)

/-! ## 5. A constant `getelementptr` initialiser, outside the static fragment -/

ll_def gepGlobalMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

@arr = dso_local global [4 x i32] [i32 1, i32 2, i32 3, i32 4], align 16
@mid = dso_local global ptr getelementptr inbounds ([4 x i32], ptr @arr, i64 0, i64 2), align 8

define dso_local i32 @main() {
  ret i32 0
}
"

#guard globalsInitOK gepGlobalMod == false

end LLVM2Lean.Tests.IR.Own.InitGlobals
